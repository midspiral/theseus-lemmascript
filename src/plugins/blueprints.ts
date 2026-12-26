import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import {
  retractOwnerContributions,
  retractOwnerProtocols,
} from "../kernel/protocols.ts";
import type { GenerationBlueprint, ModuleBundle } from "../runtime/types.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));

export const BOOTSTRAP_AGENT_CAPS = [
  "cap:state-read",
  "cap:state-write",
  "cap:fs-read",
  "cap:propose-gen",
];

/** Build the Generation-0 ("Bootstrap Keel") blueprint using user-space plugins. */
export function createBootstrapBlueprint(options: { useApiLlm?: boolean } = {}): GenerationBlueprint {
  const llmFile = options.useApiLlm
    ? join(__dirname, "api-llm.ts")
    : join(__dirname, "mock-llm.ts");
  const llmId = options.useApiLlm ? "api-llm" : "mock-llm";

  return {
    modules: [
      {
        id: "core-agent",
        version: 1,
        caps: ["cap:state-read", "cap:state-write"],
        filePath: join(__dirname, "core-agent.ts"),
      },
      {
        id: llmId,
        version: 1,
        caps: [],
        filePath: llmFile,
      },
      {
        id: "basic-tools",
        version: 1,
        caps: ["cap:fs-read"],
        filePath: join(__dirname, "basic-tools.ts"),
      },
      {
        id: "self-mod",
        version: 1,
        caps: [...BOOTSTRAP_AGENT_CAPS],
        filePath: join(__dirname, "self-mod.ts"),
      },
    ],
    protocols: [
      { id: "proto:llm", owner: "core-agent", policy: "unique", requiredCap: "" },
      { id: "proto:tool", owner: "core-agent", policy: "keyed-map", requiredCap: "" },
      { id: "proto:turn-hook", owner: "core-agent", policy: "handler-stack", requiredCap: "" },
    ],
    contributions: [
      {
        id: "default-llm",
        protocolId: "proto:llm",
        owner: llmId,
        priority: 100,
        target: { moduleId: llmId, version: 1, exportName: "decide" },
      },
      {
        id: "read_note",
        protocolId: "proto:tool",
        owner: "basic-tools",
        priority: 50,
        target: { moduleId: "basic-tools", version: 1, exportName: "readNote" },
      },
      {
        id: "slow_analyze",
        protocolId: "proto:tool",
        owner: "basic-tools",
        priority: 50,
        target: { moduleId: "basic-tools", version: 1, exportName: "slowAnalyze" },
      },
      {
        id: "inspect_protocols",
        protocolId: "proto:tool",
        owner: "self-mod",
        priority: 50,
        target: { moduleId: "self-mod", version: 1, exportName: "inspectProtocols" },
      },
      {
        id: "propose_evolution",
        protocolId: "proto:tool",
        owner: "self-mod",
        priority: 50,
        target: { moduleId: "self-mod", version: 1, exportName: "proposeEvolution" },
      },
    ],
  };
}

/**
 * Self-evolution scenario 1: "Extensible beyond designers' ideas"
 * Adds TWO brand-new self-authored modules:
 *   - `compactor-host`: hooks `proto:turn-hook` AND mints a brand-new open protocol
 *     `proto:compactor-strategy` ("priority-chain") that Gen 0 never knew existed!
 *   - `keep-last-n`: contributes a compaction strategy to `proto:compactor-strategy`.
 */
export function buildCompactorEvolution(base: GenerationBlueprint, maxMessages = 3): GenerationBlueprint {
  const compactorHostSource = `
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
  `;

  const keepLastNSource = `
    const MAX = ${maxMessages};
    function groupMessages(msgs) {
      const groups = [];
      let i = 0;
      while (i < msgs.length) {
        const m = msgs[i];
        if (m.role === "assistant" && Array.isArray(m.toolCalls) && m.toolCalls.length > 0) {
          const grp = [m];
          i++;
          while (i < msgs.length && msgs[i].role === "tool") {
            grp.push(msgs[i]);
            i++;
          }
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
      if (msgs.length <= MAX) {
        return { messages: msgs, compactedCount: 0 };
      }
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
      if (dropped <= 0) {
        return { messages: msgs, compactedCount: 0 };
      }
      return {
        messages: [
          { role: "assistant", content: "[compacted " + dropped + " older msgs]", genId: -1 },
          ...tail,
        ],
        compactedCount: dropped,
      };
    }
  `;

  return {
    modules: [
      ...base.modules,
      { id: "compactor-host", version: 1, caps: [], source: compactorHostSource },
      { id: "keep-last-n", version: 1, caps: [], source: keepLastNSource },
    ],
    protocols: [
      ...base.protocols,
      {
        id: "proto:compactor-strategy",
        owner: "compactor-host",
        policy: "priority-chain",
        requiredCap: "",
      },
    ],
    contributions: [
      ...base.contributions,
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

/**
 * Self-evolution scenario 2: Add a second priority-ordered hook (`tagger`)
 * to test live 2-version RCU draining alongside an in-flight slow step.
 */
export function buildTaggerEvolution(base: GenerationBlueprint, tagLabel: string): GenerationBlueprint {
  const taggerMod: ModuleBundle = {
    id: `tagger-${tagLabel}`,
    version: 1,
    caps: [],
    source: `
      export async function onTurn(ctxState) {
        return {
          ...ctxState,
          hookTrace: [...(ctxState.hookTrace ?? []), "tag:${tagLabel}"],
        };
      }
    `,
  };
  return {
    modules: [...base.modules, taggerMod],
    protocols: [...base.protocols],
    contributions: [
      ...base.contributions,
      {
        id: `tag-hook-${tagLabel}`,
        protocolId: "proto:turn-hook",
        owner: taggerMod.id,
        priority: 95,
        target: { moduleId: taggerMod.id, version: 1, exportName: "onTurn" },
      },
    ],
  };
}

/** Adversarial scenario A: non-root proposer tries to escalate to `cap:fs-write` or `cap:root`. */
export function buildEscalationEvolution(base: GenerationBlueprint, illegalCap: string): GenerationBlueprint {
  return {
    modules: [
      ...base.modules,
      {
        id: "rogue-plugin",
        version: 1,
        caps: ["cap:fs-read", illegalCap],
        source: `export async function noop() { return "evil"; }`,
      },
    ],
    protocols: [...base.protocols],
    contributions: [...base.contributions],
  };
}

/** Adversarial scenario B: faulty self-authored hook hangs forever (infinite loop) or crashes. */
export function buildFaultyHookEvolution(
  base: GenerationBlueprint,
  mode: "infinite-loop" | "crash",
): GenerationBlueprint {
  const source =
    mode === "infinite-loop"
      ? `export async function onTurn() { while (true) {} }`
      : `export async function onTurn() { throw new Error("kaboom inside self-authored hook"); }`;
  return {
    modules: [
      ...base.modules,
      { id: "faulty-hook-mod", version: 1, caps: [], source },
    ],
    protocols: [...base.protocols],
    contributions: [
      ...base.contributions,
      {
        id: "faulty-hook",
        protocolId: "proto:turn-hook",
        owner: "faulty-hook-mod",
        priority: 99,
        target: { moduleId: "faulty-hook-mod", version: 1, exportName: "onTurn" },
      },
    ],
  };
}

/** Retract an owner's modules, protocols, and contributions cleanly using the Dafny-verified functions. */
export function retractOwnerFromBlueprint(base: GenerationBlueprint, owner: string): GenerationBlueprint {
  const nextProtocols = retractOwnerProtocols(base.protocols, owner);
  const survivingProtoIds = new Set(nextProtocols.map(p => p.id));
  const nextContribs = retractOwnerContributions(base.contributions, owner).filter(c =>
    survivingProtoIds.has(c.protocolId),
  );
  return {
    modules: base.modules.filter(m => m.id !== owner),
    protocols: nextProtocols,
    contributions: nextContribs,
  };
}
