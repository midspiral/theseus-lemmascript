import type { ChatMessage, LlmDecision, PluginCapProxy } from "../runtime/types.ts";

/**
 * Optional real LLM API adapter plugin contributing to `proto:llm`.
 * Plugs into the exact same `proto:llm` open protocol as `mock-llm` via an
 * OpenAI-compatible chat completions endpoint (configured via env vars).
 */

export async function decide(
  payload: { messages: ChatMessage[] },
  cap: PluginCapProxy,
): Promise<LlmDecision> {
  const apiKey = process.env.OPENAI_API_KEY;
  const baseUrl = (process.env.OPENAI_BASE_URL ?? "https://api.openai.com/v1").replace(/\/$/, "");
  const model = process.env.OPENAI_MODEL ?? "gpt-4o-mini";

  if (!apiKey) {
    throw new Error("api-llm requires OPENAI_API_KEY in environment");
  }

  const { messages } = payload;
  const res = await fetch(`${baseUrl}/chat/completions`, {
    method: "POST",
    headers: {
      "content-type": "application/json",
      authorization: `Bearer ${apiKey}`,
    },
    signal: cap.signal,
    body: JSON.stringify({
      model,
      messages: messages.map(m => ({
        role: m.role === "tool" ? "user" : m.role,
        content: m.toolName ? `[tool:${m.toolName}] ${m.content}` : m.content,
      })),
    }),
  });

  if (!res.ok) {
    throw new Error(`api-llm HTTP ${res.status}: ${await res.text()}`);
  }

  const data = (await res.json()) as { choices?: Array<{ message?: { content?: string } }> };
  const content = data.choices?.[0]?.message?.content ?? "";
  return { kind: "reply", text: String(content) };
}
