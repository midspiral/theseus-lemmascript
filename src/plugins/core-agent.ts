import type { ChatMessage, LlmDecision, PluginCapProxy } from "../runtime/types.ts";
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

  // 2. Ask the active `proto:llm` provider for a decision (up to 6 tool rounds).
  for (let round = 0; round < 6; round++) {
    const decision: LlmDecision = await cap.call<LlmDecision>("protocol.invoke", {
      protocolId: "proto:llm",
      sessionId,
      payload: { sessionId, messages, lastToolResult, toolHistory, genId: cap.genId, isShadow: cap.isShadow },
    });

    if (decision.kind === "tool_call" && decision.toolName) {
      let toolOut: unknown;
      try {
        toolOut = await cap.call<unknown>("protocol.invoke", {
          protocolId: "proto:tool",
          contribId: decision.toolName,
          sessionId,
          payload: { sessionId, ...(decision.toolArgs ?? {}) },
        });
      } catch (err) {
        if (cap.isShadow) throw err;
        toolOut = {
          ok: false,
          error: err instanceof Error ? err.message : String(err),
        };
      }
      lastToolResult = { toolName: decision.toolName, output: toolOut };
      toolHistory.push(lastToolResult);
      messages = [
        ...messages,
        {
          role: "tool",
          toolName: decision.toolName,
          content: JSON.stringify(toolOut),
          genId: cap.genId,
        },
      ];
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
}
