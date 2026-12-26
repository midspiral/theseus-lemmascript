import type { ChatMessage, LlmDecision, PluginCapProxy, ToolCallRequest } from "../runtime/types.ts";
import type { Contribution } from "../kernel/protocols.ts";

/**
 * Generation-0 user-space plugin: `core-agent`
 *
 * Notice the verified microkernel (`keel.ts` / `protocols.ts`) knows NOTHING
 * about LLMs, tools, or turn hooks. This plugin mints three open protocols:
 *   - `proto:llm`       (policy: "unique")
 *   - `proto:tool`      (policy: "keyed-map")
 *   - `proto:turn-hook` (policy: "handler-stack")
 *
 * Any future self-authored plugin can hook `proto:turn-hook`, contribute tools,
 * swap `proto:llm`, OR mint brand-new protocols of its own.
 */

interface TurnHookState {
  sessionId: number;
  messages: ChatMessage[];
  hookTrace: string[];
}

function extractToolCalls(decision: LlmDecision): { calls: ToolCallRequest[]; nativeGroup: boolean } {
  if (decision.kind !== "tool_call") return { calls: [], nativeGroup: false };
  if (Array.isArray(decision.toolCalls) && decision.toolCalls.length > 0) {
    return { calls: decision.toolCalls, nativeGroup: true };
  }
  if (decision.toolName) {
    return {
      calls: [
        {
          id: decision.toolCallId,
          toolName: decision.toolName,
          toolArgs: decision.toolArgs,
        },
      ],
      nativeGroup: Boolean(decision.toolCallId),
    };
  }
  return { calls: [], nativeGroup: false };
}

export async function runTurn(
  payload: { sessionId: number; userMessage: string },
  cap: PluginCapProxy,
) {
  const { sessionId, userMessage } = payload;
  const prev = (await cap.call<ChatMessage[] | null>("cell.get", { sessionId, cellName: "transcript" })) ?? [];
  const transcript: ChatMessage[] = [
    ...prev,
    { role: "user", content: userMessage, genId: cap.genId },
  ];

  // 1. Run all `proto:turn-hook` contributors in verified priority-descending order.
  const hooks = await cap.call<Contribution[]>("protocol.resolve", { protocolId: "proto:turn-hook" });
  let ctxState: TurnHookState = { sessionId, messages: transcript, hookTrace: [] };
  for (const hook of hooks) {
    const next = await cap.call<TurnHookState | null>("protocol.invoke", {
      protocolId: "proto:turn-hook",
      contribId: hook.id,
      sessionId,
      payload: ctxState,
    });
    if (next && Array.isArray(next.messages)) {
      ctxState = next;
    }
  }

  let messages: ChatMessage[] = ctxState.messages;
  const hookTrace: string[] = ctxState.hookTrace ?? [];
  let lastToolResult: { toolName: string; output: unknown } | null = null;
  const toolHistory: Array<{ toolName: string; output: unknown }> = [];
  let completedTools = 0;

  // 2. Ask the active `proto:llm` provider for a decision (up to 6 tool rounds).
  try {
    for (let round = 0; round < 6; round++) {
      const decision: LlmDecision = await cap.call<LlmDecision>("protocol.invoke", {
        protocolId: "proto:llm",
        sessionId,
        payload: { sessionId, messages, lastToolResult, toolHistory, genId: cap.genId, isShadow: cap.isShadow },
      });

      const { calls, nativeGroup } = extractToolCalls(decision);
      if (calls.length > 0) {
        if (nativeGroup) {
          messages = [
            ...messages,
            {
              role: "assistant",
              content: decision.text ?? "",
              toolCalls: calls.map((c, idx) => ({
                id: c.id ?? `call_${round}_${idx}`,
                toolName: c.toolName,
                toolArgs: c.toolArgs ?? {},
              })),
              genId: cap.genId,
            },
          ];
        }

        for (let idx = 0; idx < calls.length; idx++) {
          const req = calls[idx];
          const callId = nativeGroup ? (req.id ?? `call_${round}_${idx}`) : undefined;
          let rawOut: unknown;
          try {
            rawOut = await cap.call<unknown>("protocol.invoke", {
              protocolId: "proto:tool",
              contribId: req.toolName,
              sessionId,
              payload: { sessionId, ...(req.toolArgs ?? {}) },
            });
          } catch (err) {
            if (cap.isShadow || cap.signal.aborted) throw err;
            rawOut = {
              ok: false,
              error: err instanceof Error ? err.message : String(err),
            };
          }

          // Normalize `undefined` tool output at the source so durable transcript & REPL always hold valid JSON.
          const toolOut = rawOut === undefined ? null : rawOut;
          const serializedOut = JSON.stringify(toolOut) ?? "null";
          lastToolResult = { toolName: req.toolName, output: toolOut };
          toolHistory.push(lastToolResult);
          completedTools += 1;
          messages = [
            ...messages,
            {
              role: "tool",
              toolName: req.toolName,
              ...(callId ? { toolCallId: callId } : {}),
              content: serializedOut,
              genId: cap.genId,
            },
          ];
        }
        continue;
      }

      const reply = decision.text ?? "";
      messages = [
        ...messages,
        { role: "assistant", content: reply, genId: cap.genId },
      ];
      await cap.call("cell.set", { sessionId, cellName: "transcript", value: messages });
      return {
        reply,
        genId: cap.genId,
        transcriptLen: messages.length,
        hookTrace,
        lastToolResult,
        toolHistory,
      };
    }

    throw new Error("core-agent exceeded max tool rounds");
  } catch (err) {
    // Partial-success durability: if a live, non-aborted turn already completed one or more tools
    // (e.g. `propose_evolution` committed G1, then the follow-up LLM request failed with HTTP 503),
    // checkpoint the user + completed tool messages without ever writing after cancellation/fencing.
    if (!cap.isShadow && !cap.signal.aborted && completedTools > 0) {
      try {
        await cap.call("cell.set", { sessionId, cellName: "transcript", value: messages });
      } catch {
        // Host fence or cell error must not mask the original turn failure.
      }
    }
    throw err;
  }
}
