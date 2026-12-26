import type { Contribution } from "../kernel/protocols.ts";
import type {
  ChatMessage,
  LlmDecision,
  PluginCapProxy,
  ProtocolIntrospection,
} from "../runtime/types.ts";

/**
 * Real LLM API adapter plugin contributing to `proto:llm`.
 *
 * Plugs into the exact same `proto:llm` open protocol as `mock-llm` via any
 * OpenAI-compatible `/chat/completions` endpoint (configured via `OPENAI_API_KEY`,
 * `OPENAI_BASE_URL`, `OPENAI_MODEL`), with full tool-calling support so a real
 * model can inspect live protocols and author/shadow-test/install self-modifications
 * through `propose_evolution`.
 */

export interface OpenAiToolDef {
  type: "function";
  function: {
    name: string;
    description: string;
    parameters: Record<string, unknown>;
  };
}

const KNOWN_TOOL_SCHEMAS: Record<string, { description: string; parameters: Record<string, unknown> }> = {
  read_note: {
    description: "Read a note from the host virtual note store by path.",
    parameters: {
      type: "object",
      properties: { path: { type: "string", description: "Note path (e.g. mission.md)" } },
      required: ["path"],
    },
  },
  slow_analyze: {
    description: "Run a cancellable simulated analysis step taking delayMs milliseconds.",
    parameters: {
      type: "object",
      properties: { delayMs: { type: "number", description: "Duration in milliseconds" } },
    },
  },
  inspect_protocols: {
    description: "Introspect all live open protocols and their priority-ordered contributors in the current generation.",
    parameters: { type: "object", properties: {} },
  },
  propose_evolution: {
    description:
      "Propose, shadow-test against cloned live session cells, and atomically commit a new generation by patching the current blueprint (adding inline ESM modules, minting new open protocols, swapping contributions, or cleanly retracting an owner).",
    parameters: {
      type: "object",
      properties: {
        patch: {
          type: "object",
          properties: {
            retractOwner: { type: "string", description: "Module/owner ID to retract relationally" },
            removeModuleIds: { type: "array", items: { type: "string" } },
            removeContributions: {
              type: "array",
              items: {
                type: "object",
                properties: { protocolId: { type: "string" }, id: { type: "string" } },
                required: ["protocolId", "id"],
              },
            },
            addModules: {
              type: "array",
              items: {
                type: "object",
                properties: {
                  id: { type: "string" },
                  version: { type: "number" },
                  caps: { type: "array", items: { type: "string" } },
                  source: { type: "string", description: "Inline ESM module source code" },
                },
                required: ["id", "version", "caps", "source"],
              },
            },
            addProtocols: {
              type: "array",
              items: {
                type: "object",
                properties: {
                  id: { type: "string" },
                  owner: { type: "string" },
                  policy: { type: "string", enum: ["unique", "keyed-map", "priority-chain", "handler-stack"] },
                  requiredCap: { type: "string" },
                },
                required: ["id", "owner", "policy", "requiredCap"],
              },
            },
            addContributions: {
              type: "array",
              items: {
                type: "object",
                properties: {
                  id: { type: "string" },
                  protocolId: { type: "string" },
                  owner: { type: "string" },
                  priority: { type: "number" },
                  target: {
                    type: "object",
                    properties: {
                      moduleId: { type: "string" },
                      version: { type: "number" },
                      exportName: { type: "string" },
                    },
                    required: ["moduleId", "version", "exportName"],
                  },
                },
                required: ["id", "protocolId", "owner", "priority", "target"],
              },
            },
          },
        },
        shadowCheck: {
          type: "object",
          properties: {
            sessionId: { type: "number" },
            probeMessage: { type: "string" },
            expectHookPrefix: { type: "string" },
            expectNoHookPrefix: { type: "string" },
            maxTranscriptLen: { type: "number" },
          },
        },
        scenario: {
          type: "string",
          description: "Optional built-in user-space scenario: compactor | replace-compactor | retract-compactor",
        },
      },
    },
  },
};

/** Build OpenAI-compatible `tools` definitions dynamically from live `proto:tool` contributors. */
export function buildOpenAiTools(contribs: Contribution[]): OpenAiToolDef[] {
  return contribs.map((c) => {
    const known = KNOWN_TOOL_SCHEMAS[c.id];
    return {
      type: "function",
      function: {
        name: c.id,
        description:
          known?.description ??
          `User-space tool "${c.id}" contributed by module "${c.owner}" (${c.target.moduleId}.${c.target.exportName}).`,
        parameters: known?.parameters ?? {
          type: "object",
          additionalProperties: true,
        },
      },
    };
  });
}

export interface OpenAiChatResponse {
  choices?: Array<{
    message?: {
      content?: string | null;
      tool_calls?: Array<{
        id?: string;
        type?: string;
        function?: { name?: string; arguments?: string };
      }>;
    };
  }>;
}

/** Parse an OpenAI `/chat/completions` JSON response into a Theseus `LlmDecision`. */
export function parseOpenAiDecision(data: OpenAiChatResponse): LlmDecision {
  const msg = data.choices?.[0]?.message;
  const firstCall = msg?.tool_calls?.[0];
  if (firstCall?.function?.name) {
    let toolArgs: Record<string, unknown> = {};
    const rawArgs = firstCall.function.arguments;
    if (typeof rawArgs === "string" && rawArgs.trim().length > 0) {
      const parsed = JSON.parse(rawArgs);
      if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
        toolArgs = parsed as Record<string, unknown>;
      }
    }
    return {
      kind: "tool_call",
      toolName: firstCall.function.name,
      toolArgs,
    };
  }
  return { kind: "reply", text: String(msg?.content ?? "") };
}

export async function decide(
  payload: { messages: ChatMessage[]; genId?: number },
  cap: PluginCapProxy,
): Promise<LlmDecision> {
  const apiKey = process.env.OPENAI_API_KEY;
  const baseUrl = (process.env.OPENAI_BASE_URL ?? "https://api.openai.com/v1").replace(/\/$/, "");
  const model = process.env.OPENAI_MODEL ?? "gpt-4o-mini";

  if (!apiKey) {
    throw new Error("api-llm requires OPENAI_API_KEY in environment");
  }

  const [toolContribs, protocols] = await Promise.all([
    cap.call<Contribution[]>("protocol.resolve", { protocolId: "proto:tool" }),
    cap.call<ProtocolIntrospection[]>("protocol.list"),
  ]);
  const tools = buildOpenAiTools(toolContribs);

  const systemPrompt = [
    `You are an agent running inside Theseus (generation ${cap.genId}).`,
    `Live open protocols: ${protocols.map(p => `${p.id}(${p.policy})`).join(", ")}.`,
    `You may call available tools, including inspect_protocols and propose_evolution to safely self-evolve your own harness.`,
  ].join(" ");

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
      messages: [
        { role: "system", content: systemPrompt },
        ...messages.map(m => ({
          role: m.role === "tool" ? "user" : m.role,
          content: m.toolName ? `[tool:${m.toolName}] ${m.content}` : m.content,
        })),
      ],
      ...(tools.length > 0 ? { tools, tool_choice: "auto" } : {}),
    }),
  });

  if (!res.ok) {
    throw new Error(`api-llm HTTP ${res.status}: ${await res.text()}`);
  }

  const data = (await res.json()) as OpenAiChatResponse;
  return parseOpenAiDecision(data);
}
