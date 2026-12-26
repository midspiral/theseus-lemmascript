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
 * OpenAI-compatible `/chat/completions` endpoint. All model & provider choices
 * live in `.env` (see `.env.example`) rather than being baked into plugin code:
 *   - `OPENAI_API_KEY`           (required)
 *   - `OPENAI_MODEL`             (required, e.g. `gpt-6-luna`, `gpt-6.2-sol`, ...)
 *   - `OPENAI_BASE_URL`          (optional, defaults to `https://api.openai.com/v1`)
 *   - `OPENAI_REASONING_EFFORT`  (optional, forwarded as `reasoning_effort` when set)
 *   - `THESEUS_SHADOW_USE_API`   (optional, set `1` to call the API during shadow probes)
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

/** Build the `/chat/completions` JSON body strictly from the provided options (no model heuristics). */
export function buildOpenAiRequestBody(params: {
  model: string;
  systemPrompt: string;
  messages: ChatMessage[];
  tools: OpenAiToolDef[];
  reasoningEffort?: string;
}): Record<string, unknown> {
  const { model, systemPrompt, messages, tools, reasoningEffort } = params;
  const body: Record<string, unknown> = {
    model,
    messages: [
      { role: "system", content: systemPrompt },
      ...messages.map(m => ({
        role: m.role === "tool" ? "user" : m.role,
        content: m.toolName ? `[tool:${m.toolName}] ${m.content}` : m.content,
      })),
    ],
  };

  if (tools.length > 0) {
    body.tools = tools;
    body.tool_choice = "auto";
  }

  if (reasoningEffort && reasoningEffort.trim().length > 0) {
    body.reasoning_effort = reasoningEffort.trim();
  }

  return body;
}

function buildSystemPrompt(genId: number, protocols: ProtocolIntrospection[]): string {
  return [
    `You are an agent running inside Theseus (generation ${genId}), a verified self-modifying agent harness.`,
    `Live open protocols: ${protocols.map(p => `${p.id}(${p.policy})`).join(", ")}.`,
    `You may call any live tool, including inspect_protocols and propose_evolution, to evolve your own harness live.`,
    `Plugin authoring contract when using propose_evolution.patch.addModules:`,
    `- Modules are plain inline ESM (no imports of host files; pure JS).`,
    `- proto:turn-hook exports: \`export async function onTurn(ctxState, cap)\` where \`ctxState = { sessionId, messages, hookTrace }\`; return \`{ ...ctxState, messages, hookTrace }\`.`,
    `- proto:tool exports: \`export async function fnName(payload, cap)\` returning JSON-serializable output.`,
    `- \`cap.call(op, args)\` supports: \`protocol.list\`, \`protocol.resolve\`, \`protocol.invoke\` ({ protocolId, contribId?, sessionId, payload }), \`cell.get\`, \`cell.set\`, \`note.read\`.`,
    `- Keep \`caps: []\` on pure hooks/tools (self-mod cannot grant cap:fs-write or cap:root). Contribution (protocolId, id) pairs must be unique.`,
    `- Note: a newly committed generation takes effect on the NEXT user turn (the current turn remains RCU-pinned to generation ${genId}).`,
  ].join("\n");
}

export async function decide(
  payload: { messages: ChatMessage[]; genId?: number },
  cap: PluginCapProxy,
): Promise<LlmDecision> {
  const apiKey = process.env.OPENAI_API_KEY;
  const model = process.env.OPENAI_MODEL;
  const baseUrl = (process.env.OPENAI_BASE_URL ?? "https://api.openai.com/v1").replace(/\/$/, "");

  if (!apiKey) {
    throw new Error("api-llm requires OPENAI_API_KEY in environment (.env)");
  }
  if (!model) {
    throw new Error("api-llm requires OPENAI_MODEL in environment (.env, see .env.example)");
  }

  // In shadow verification mode, fast-ack by default so shadow-testing LLM-authored hooks/tools
  // is instant, deterministic, and free (opt in to live shadow API calls with THESEUS_SHADOW_USE_API=1).
  if (cap.isShadow && process.env.THESEUS_SHADOW_USE_API !== "1") {
    return {
      kind: "reply",
      text: `[shadow-ack gen ${cap.genId}] ok (${payload.messages.length} msgs)`,
    };
  }

  const [toolContribs, protocols] = await Promise.all([
    cap.call<Contribution[]>("protocol.resolve", { protocolId: "proto:tool" }),
    cap.call<ProtocolIntrospection[]>("protocol.list"),
  ]);
  const tools = buildOpenAiTools(toolContribs);
  const systemPrompt = buildSystemPrompt(cap.genId, protocols);
  const body = buildOpenAiRequestBody({
    model,
    systemPrompt,
    messages: payload.messages,
    tools,
    reasoningEffort: process.env.OPENAI_REASONING_EFFORT,
  });

  const res = await fetch(`${baseUrl}/chat/completions`, {
    method: "POST",
    headers: {
      "content-type": "application/json",
      authorization: `Bearer ${apiKey}`,
    },
    signal: cap.signal,
    body: JSON.stringify(body),
  });

  if (!res.ok) {
    throw new Error(`api-llm HTTP ${res.status}: ${await res.text()}`);
  }

  const data = (await res.json()) as OpenAiChatResponse;
  return parseOpenAiDecision(data);
}
