import type { ChatMessage, LlmDecision } from "../runtime/types.ts";

/**
 * Generation-0 user-space plugin: `mock-llm`
 *
 * Deterministic, replayable provider contributing to `proto:llm`.
 * Drives reproducible demos, shadow replay, and MBT without external API keys.
 */

export async function decide(payload: {
  messages: ChatMessage[];
  lastToolResult: { toolName: string; output: unknown } | null;
  genId: number;
}): Promise<LlmDecision> {
  const { messages, lastToolResult, genId } = payload;
  if (lastToolResult) {
    return {
      kind: "reply",
      text: `[gen ${genId}] Tool ${lastToolResult.toolName} completed: ${JSON.stringify(lastToolResult.output)}`,
    };
  }

  const lastUser = [...messages].reverse().find(m => m.role === "user");
  const text = lastUser ? String(lastUser.content) : "";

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
    return {
      kind: "tool_call",
      toolName: "propose_evolution",
      toolArgs: { scenario: text.slice("evolve:".length).trim() },
    };
  }

  return {
    kind: "reply",
    text: `[gen ${genId}] Ack (${messages.length} msgs in live context): ${text}`,
  };
}
