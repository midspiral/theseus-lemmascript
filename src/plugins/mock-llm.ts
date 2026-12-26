import type { ChatMessage, LlmDecision, ProtocolIntrospection } from "../runtime/types.ts";

/**
 * Generation-0 user-space plugin: `mock-llm`
 *
 * Deterministic, replayable provider contributing to `proto:llm`.
 * Demonstrates genuinely agent-driven self-evolution from INSIDE user space:
 *  - Observes growing context (`messages.length >= 8` in live mode)
 *  - Introspects live protocols (`inspect_protocols`)
 *  - Authors inline JS plugins & mints `proto:compactor-strategy` via `propose_evolution`
 *    with a `shadowCheck` replayed against the session's prior turns
 *  - Supports replacing the active compaction strategy or cleanly retracting the protocol
 *    all through the ordinary `core-agent` turn loop.
 */

const CONTEXT_THRESHOLD = 8;

/**
 * Respect explicit user retraction across subsequent turns: once the user asks to retract
 * the compactor, do not autonomously reinstall it unless the user explicitly invokes
 * `evolve:compactor` again later in the conversation.
 */
function wasCompactorRetracted(messages: ChatMessage[]): boolean {
  let retracted = false;
  for (const m of messages) {
    if (m.role !== "user") continue;
    const c = String(m.content).toLowerCase();
    if (c === "evolve:retract-compactor" || c.includes("retract compactor")) {
      retracted = true;
    } else if (c === "evolve:compactor") {
      retracted = false;
    }
  }
  return retracted;
}

function buildCompactorPatch(maxMessages: number) {
  return {
    addModules: [
      {
        id: "compactor-host",
        version: 1,
        caps: [],
        source: `
          export async function onTurn(ctxState, cap) {
            const strategies = await cap.call("protocol.resolve", { protocolId: "proto:compactor-strategy" });
            let messages = ctxState.messages;
            const hookTrace = [...(ctxState.hookTrace ?? [])];
            for (const strat of strategies) {
              const res = await cap.call("protocol.invoke", {
                protocolId: "proto:compactor-strategy",
                contribId: strat.id,
                sessionId: ctxState.sessionId,
                payload: { messages },
              });
              if (res && Array.isArray(res.messages)) {
                messages = res.messages;
                hookTrace.push("compactor:" + strat.id + "(" + res.compactedCount + ")");
              }
            }
            return { ...ctxState, messages, hookTrace };
          }
        `,
      },
      {
        id: "keep-last-n",
        version: 1,
        caps: [],
        source: `
          const MAX = ${maxMessages};
          function groupMessages(msgs) {
            const groups = [];
            let i = 0;
            while (i < msgs.length) {
              const m = msgs[i];
              if (m.role === "assistant" && Array.isArray(m.toolCalls) && m.toolCalls.length > 0) {
                const grp = [m];
                i++;
                while (i < msgs.length && msgs[i].role === "tool") { grp.push(msgs[i]); i++; }
                groups.push(grp);
              } else if (m.role === "tool") {
                if (groups.length > 0) groups[groups.length - 1].push(m);
                i++;
              } else {
                groups.push([m]);
                i++;
              }
            }
            return groups;
          }
          export async function compact(payload) {
            const msgs = payload.messages ?? [];
            if (msgs.length <= MAX) return { messages: msgs, compactedCount: 0 };
            const groups = groupMessages(msgs);
            const keptGroups = [];
            let keptLen = 0;
            for (let g = groups.length - 1; g >= 0; g--) {
              const grp = groups[g];
              if (keptGroups.length === 0 || keptLen + grp.length <= MAX) {
                keptGroups.unshift(grp);
                keptLen += grp.length;
              } else {
                break;
              }
            }
            const tail = keptGroups.flat();
            const dropped = msgs.length - tail.length;
            if (dropped <= 0) return { messages: msgs, compactedCount: 0 };
            return {
              messages: [
                { role: "assistant", content: "[compacted " + dropped + " older msgs]", genId: -1 },
                ...tail,
              ],
              compactedCount: dropped,
            };
          }
        `,
      },
    ],
    addProtocols: [
      {
        id: "proto:compactor-strategy",
        owner: "compactor-host",
        policy: "priority-chain",
        requiredCap: "",
      },
    ],
    addContributions: [
      {
        id: "compactor-hook",
        protocolId: "proto:turn-hook",
        owner: "compactor-host",
        priority: 80,
        target: { moduleId: "compactor-host", version: 1, exportName: "onTurn" },
      },
      {
        id: "keep-last-n-strat",
        protocolId: "proto:compactor-strategy",
        owner: "keep-last-n",
        priority: 100,
        target: { moduleId: "keep-last-n", version: 1, exportName: "compact" },
      },
    ],
  };
}

function buildKeywordReplacementPatch() {
  return {
    removeModuleIds: ["keep-last-n"],
    removeContributions: [
      { protocolId: "proto:compactor-strategy", id: "keep-last-n-strat" },
    ],
    addModules: [
      {
        id: "keyword-compactor",
        version: 1,
        caps: [],
        source: `
          const TAIL = 2;
          function groupMessages(msgs) {
            const groups = [];
            let i = 0;
            while (i < msgs.length) {
              const m = msgs[i];
              if (m.role === "assistant" && Array.isArray(m.toolCalls) && m.toolCalls.length > 0) {
                const grp = [m];
                i++;
                while (i < msgs.length && msgs[i].role === "tool") { grp.push(msgs[i]); i++; }
                groups.push(grp);
              } else if (m.role === "tool") {
                if (groups.length > 0) groups[groups.length - 1].push(m);
                i++;
              } else {
                groups.push([m]);
                i++;
              }
            }
            return groups;
          }
          export async function compact(payload) {
            const msgs = payload.messages ?? [];
            const groups = groupMessages(msgs);
            if (groups.length <= TAIL + 1) return { messages: msgs, compactedCount: 0 };
            const headGroups = groups.slice(0, -TAIL);
            const tailGroups = groups.slice(-TAIL);
            const pinnedGroups = headGroups.filter(grp =>
              grp.some(m => typeof m.content === "string" && (m.content.includes("CRITICAL") || m.content.includes("mission")))
            );
            const kept = [...pinnedGroups.slice(-1).flat(), ...tailGroups.flat()];
            const dropped = msgs.length - kept.length;
            if (dropped <= 0) return { messages: msgs, compactedCount: 0 };
            return {
              messages: [
                { role: "assistant", content: "[keyword-compacted " + dropped + " msgs; pinned " + pinnedGroups.length + "]", genId: -1 },
                ...kept,
              ],
              compactedCount: dropped,
            };
          }
        `,
      },
    ],
    addContributions: [
      {
        id: "keyword-preserving-strat",
        protocolId: "proto:compactor-strategy",
        owner: "keyword-compactor",
        priority: 110,
        target: { moduleId: "keyword-compactor", version: 1, exportName: "compact" },
      },
    ],
  };
}

export async function decide(payload: {
  sessionId?: number;
  messages: ChatMessage[];
  lastToolResult: { toolName: string; output: unknown } | null;
  toolHistory?: Array<{ toolName: string; output: unknown }>;
  genId: number;
  isShadow?: boolean;
}): Promise<LlmDecision> {
  const { messages, lastToolResult, genId, isShadow } = payload;
  const sessionId = Number(payload.sessionId ?? 1);
  const lastUser = [...messages].reverse().find(m => m.role === "user");
  const text = lastUser ? String(lastUser.content) : "";

  // Multi-step agent loop: after inspecting protocols, decide whether to propose an evolution
  if (lastToolResult?.toolName === "inspect_protocols" && text !== "inspect") {
    const info = lastToolResult.output as { protocols?: ProtocolIntrospection[] };
    const protos = info.protocols ?? [];
    const compactorProto = protos.find(p => p.id === "proto:compactor-strategy");

    // Case A: User asked to replace the compaction strategy
    if (text === "evolve:replace-compactor" || text.toLowerCase().includes("replace compactor")) {
      if (!compactorProto) {
        return { kind: "reply", text: `[gen ${genId}] No proto:compactor-strategy installed to replace.` };
      }
      return {
        kind: "tool_call",
        toolName: "propose_evolution",
        toolArgs: {
          sessionId,
          patch: buildKeywordReplacementPatch(),
          shadowCheck: {
            sessionId,
            probeMessage: "shadow-verify-keyword-compactor",
            expectHookPrefix: "compactor:keyword-preserving-strat(",
          },
        },
      };
    }

    // Case B: User asked to retract the compaction mechanism
    if (text === "evolve:retract-compactor" || text.toLowerCase().includes("retract compactor")) {
      if (!compactorProto) {
        return { kind: "reply", text: `[gen ${genId}] proto:compactor-strategy is already absent.` };
      }
      const strategyOwners = compactorProto.contributors.map(c => c.owner);
      return {
        kind: "tool_call",
        toolName: "propose_evolution",
        toolArgs: {
          sessionId,
          patch: {
            retractOwner: compactorProto.owner,
            removeModuleIds: strategyOwners,
          },
          shadowCheck: {
            sessionId,
            probeMessage: "shadow-verify-retract-compactor",
            expectNoHookPrefix: "compactor:",
          },
        },
      };
    }

    // Case C: Context grew past threshold without a compactor — invent & shadow-test one!
    if (!compactorProto) {
      return {
        kind: "tool_call",
        toolName: "propose_evolution",
        toolArgs: {
          sessionId,
          patch: buildCompactorPatch(3),
          shadowCheck: {
            sessionId,
            probeMessage: "shadow-verify-compactor",
            expectHookPrefix: "compactor:keep-last-n-strat(",
            maxTranscriptLen: 5,
          },
        },
      };
    }

    // Compactor already exists; answer normally
    return {
      kind: "reply",
      text: `[gen ${genId}] Ack (${messages.length} msgs in live context): ${text}`,
    };
  }

  if (lastToolResult) {
    return {
      kind: "reply",
      text: `[gen ${genId}] Tool ${lastToolResult.toolName} completed: ${JSON.stringify(lastToolResult.output)}`,
    };
  }

  if (text.startsWith("read ")) {
    return {
      kind: "tool_call",
      toolName: "read_note",
      toolArgs: { path: text.slice(5).trim() },
    };
  }

  if (text.startsWith("slow ")) {
    const ms = Number(text.slice(5).trim()) || 50;
    return {
      kind: "tool_call",
      toolName: "slow_analyze",
      toolArgs: { delayMs: ms },
    };
  }

  if (text === "inspect") {
    return {
      kind: "tool_call",
      toolName: "inspect_protocols",
      toolArgs: {},
    };
  }

  if (text.startsWith("evolve:")) {
    const scenario = text.slice("evolve:".length).trim();
    if (scenario === "replace-compactor" || scenario === "retract-compactor") {
      return {
        kind: "tool_call",
        toolName: "inspect_protocols",
        toolArgs: {},
      };
    }
    return {
      kind: "tool_call",
      toolName: "propose_evolution",
      toolArgs: { sessionId, scenario },
    };
  }

  if (
    !isShadow &&
    (text.toLowerCase().includes("replace compactor") ||
      text.toLowerCase().includes("retract compactor"))
  ) {
    return {
      kind: "tool_call",
      toolName: "inspect_protocols",
      toolArgs: {},
    };
  }

  // Autonomous observation: when live context grows past CONTEXT_THRESHOLD (and the user
  // hasn't explicitly retracted the compactor), inspect live protocols and self-evolve one!
  if (!isShadow && messages.length >= CONTEXT_THRESHOLD && !wasCompactorRetracted(messages)) {
    return {
      kind: "tool_call",
      toolName: "inspect_protocols",
      toolArgs: {},
    };
  }

  return {
    kind: "reply",
    text: `[gen ${genId}] Ack (${messages.length} msgs in live context): ${text}`,
  };
}
