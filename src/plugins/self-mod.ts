import {
  retractOwnerContributions,
  retractOwnerProtocols,
  type Contribution,
  type ProtocolDef,
} from "../kernel/protocols.ts";
import type {
  GenerationBlueprint,
  ModuleBundle,
  PluginCapProxy,
  ProtocolIntrospection,
} from "../runtime/types.ts";
import type { ShadowCheckSpec } from "../runtime/vessel.ts";

/**
 * Generation-0 user-space plugin: `self-mod`
 *
 * Runs entirely inside the isolated generation Worker Thread:
 * - Holds `cap:propose-gen` (and explicitly NOT `cap:root` or `cap:fs-write`).
 * - Can introspect every live open protocol (`inspect_protocols`) and read its own
 *   current generation blueprint (`blueprint.get`).
 * - Can construct, shadow-test against cloned prior turns, install, replace, and
 *   retract generations entirely from user space (`propose_evolution`), without
 *   any host-side blueprint construction.
 */

export interface BlueprintPatch {
  /** Cleanly retract an owner's modules, owned protocols, and dependent contributions (verified). */
  retractOwner?: string;
  /** Remove specific modules by ID (e.g. when replacing one strategy contributor). */
  removeModuleIds?: string[];
  /** Remove specific `(protocolId, id)` contributions (e.g. when swapping a strategy). */
  removeContributions?: Array<{ protocolId: string; id: string }>;
  /** Add brand-new user-space modules (typically inline ESM `source`). */
  addModules?: ModuleBundle[];
  /** Mint brand-new open protocols unknown to Generation 0 or the kernel. */
  addProtocols?: ProtocolDef[];
  /** Register symbolic contributions to existing or newly minted protocols. */
  addContributions?: Contribution[];
}

export function applyBlueprintPatch(
  base: GenerationBlueprint,
  patch: BlueprintPatch,
): GenerationBlueprint {
  let modules = [...base.modules];
  let protocols = [...base.protocols];
  let contributions = [...base.contributions];

  if (patch.retractOwner) {
    const owner = patch.retractOwner;
    protocols = retractOwnerProtocols(protocols, owner);
    const survivingProtos = new Set(protocols.map(p => p.id));
    contributions = retractOwnerContributions(contributions, owner).filter(c =>
      survivingProtos.has(c.protocolId),
    );
    modules = modules.filter(m => m.id !== owner);
  }

  if (patch.removeContributions && patch.removeContributions.length > 0) {
    const dropSet = new Set(patch.removeContributions.map(r => `${r.protocolId}\0${r.id}`));
    contributions = contributions.filter(c => !dropSet.has(`${c.protocolId}\0${c.id}`));
  }

  if (patch.removeModuleIds && patch.removeModuleIds.length > 0) {
    const dropMods = new Set(patch.removeModuleIds);
    modules = modules.filter(m => !dropMods.has(m.id));
    contributions = contributions.filter(
      c => !dropMods.has(c.owner) && !dropMods.has(c.target.moduleId),
    );
  }

  if (patch.addModules) {
    modules = [...modules, ...patch.addModules];
  }
  if (patch.addProtocols) {
    protocols = [...protocols, ...patch.addProtocols];
  }
  if (patch.addContributions) {
    contributions = [...contributions, ...patch.addContributions];
  }

  return { modules, protocols, contributions };
}

function buildScenarioPatch(scenario: string, sessionId: number): {
  patch: BlueprintPatch;
  shadowCheck: ShadowCheckSpec;
} | null {
  if (scenario === "compactor") {
    return {
      patch: {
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
              const MAX = 3;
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
      },
      shadowCheck: {
        sessionId,
        probeMessage: "shadow-replay-compactor",
        expectHookPrefix: "compactor:keep-last-n-strat(",
        maxTranscriptLen: 5,
      },
    };
  }

  if (scenario === "replace-compactor") {
    return {
      patch: {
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
      },
      shadowCheck: {
        sessionId,
        probeMessage: "shadow-replay-keyword-compactor",
        expectHookPrefix: "compactor:keyword-preserving-strat(",
      },
    };
  }

  if (scenario === "retract-compactor") {
    return {
      patch: {
        retractOwner: "compactor-host",
        removeModuleIds: ["keep-last-n", "keyword-compactor"],
      },
      shadowCheck: {
        sessionId,
        probeMessage: "shadow-replay-retract",
        expectNoHookPrefix: "compactor:",
      },
    };
  }

  return null;
}

export async function inspectProtocols(_payload: Record<string, unknown>, cap: PluginCapProxy) {
  const protocols = await cap.call<ProtocolIntrospection[]>("protocol.list");
  return { genId: cap.genId, protocols };
}

export async function proposeEvolution(
  payload: {
    sessionId?: number;
    blueprint?: GenerationBlueprint;
    patch?: BlueprintPatch;
    scenario?: string;
    shadowCheck?: ShadowCheckSpec;
  },
  cap: PluginCapProxy,
) {
  const sessionId = Number(payload.sessionId ?? cap.sessionId ?? 1);

  if (payload.blueprint) {
    return await cap.call("evolve.propose", {
      blueprint: payload.blueprint,
      shadowCheck: payload.shadowCheck,
    });
  }

  if (payload.patch) {
    const current = await cap.call<GenerationBlueprint>("blueprint.get");
    const nextBp = applyBlueprintPatch(current, payload.patch);
    return await cap.call("evolve.propose", {
      blueprint: nextBp,
      shadowCheck: payload.shadowCheck,
    });
  }

  if (payload.scenario) {
    const built = buildScenarioPatch(payload.scenario, sessionId);
    if (!built) {
      return { ok: false, reason: `Unknown evolution scenario "${payload.scenario}"` };
    }
    const current = await cap.call<GenerationBlueprint>("blueprint.get");
    const nextBp = applyBlueprintPatch(current, built.patch);
    return await cap.call("evolve.propose", {
      blueprint: nextBp,
      shadowCheck: payload.shadowCheck ?? built.shadowCheck,
    });
  }

  return { ok: false, reason: "No blueprint, patch, or scenario supplied" };
}
