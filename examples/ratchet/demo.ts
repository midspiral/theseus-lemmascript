import { fileURLToPath } from "node:url";

import { Vessel } from "../../src/vessel.ts";
import { EVOLVE_CAP, type Blueprint } from "../../src/types.ts";
import {
  CAND_BRACE_ESCAPE,
  CAND_DOWNGRADE_TO_P0,
  CAND_DOWNGRADE_TO_P1,
  CAND_EQUAL_SHARE_P0,
  CAND_EQUAL_SHARE_P1,
  CAND_GREEDY_P0,
  CAND_GREEDY_P1,
  CAND_VACUOUS_FALSE,
  CAND_WATERFILL_P1,
  CAND_WATERFILL_P2,
  type RatchetCandidate,
} from "./candidates.ts";
import { createRatchetPreBootGate, createRatchetShadowGate, getActiveSpecMeta } from "./ratchet-gate.ts";

/**
 * Purely application-level showcase on untouched `src/`:
 *   Self-Strengthening (Ratcheting) Specifications (`P0 -> P1 -> P2`)
 *
 * No LLM runs during this deterministic demo. The host seeds a fixed candidate repertoire
 * per anomaly type (`starvationCandidates`, `wasteCandidates`, `tightenFairnessCandidate`) in
 * Session 1 state, then sends only ordinary workloads (`runAndReflect`):
 *   - Gen 0 (`P0:root`, `greedy`) starves `[10,10,10], 12 -> [10,2,0]` -> Worker evolves code
 *     under `P0` to `equal-share-v3`.
 *   - Gen 1 (`P0:root`, `equal-share-v3`) wastes 6 units on `[1,1,10], 12 -> [1,1,4]` -> Worker
 *     reflects on its active spec (`P0:root`) and ratchets `P0 -> P1:work-conserving`, then
 *     `P1 -> P2:work-conserving+maxmin-ef1` (internalizing fairness into the formal spec).
 *   - Once `P2` is active, forward `evolve` can NEVER weaken `P2 -> P1`, `P2 -> P0`, or cheat
 *     with vacuous `false`; only host-initiated `rollback` can step back to an earlier generation
 *     (which still satisfies immutable Root `P0`).
 */

const RATCHET_AGENT_SOURCE = `
  function isStarved(requests, budget, alloc) {
    const pos = requests.filter(r => r > 0).length;
    if (pos === 0 || budget < pos) return false;
    return requests.some((r, i) => r > 0 && (alloc[i] ?? 0) === 0);
  }

  function wastedBudget(requests, budget, alloc) {
    const totalReq = requests.reduce((a, b) => a + b, 0);
    const target = Math.min(budget, totalReq);
    const given = alloc.reduce((a, b) => a + b, 0);
    return Math.max(0, target - given);
  }

  async function buildNextBlueprint(candidate, cap) {
    const bp = await cap.call("blueprint.get");
    const prevIds = new Set(bp.contributions.filter(c => c.protocolId === "proto:allocator").map(c => c.moduleId));
    return {
      modules: [
        ...bp.modules.filter(m => !prevIds.has(m.id)),
        {
          id: candidate.id,
          caps: [],
          lang: "ts",
          source: candidate.sourceTs,
          meta: {
            specName: candidate.spec.specName,
            specDfy: candidate.spec.specDfy,
            proofDfy: candidate.proofDfy,
          },
        },
      ],
      protocols: bp.protocols,
      contributions: [
        ...bp.contributions.filter(c => c.protocolId !== "proto:allocator"),
        {
          id: "allocator-impl",
          protocolId: "proto:allocator",
          owner: candidate.id,
          priority: 100,
          moduleId: candidate.id,
          exportName: candidate.exportName ?? "allocate",
        },
      ],
    };
  }

  async function currentSpecName(cap) {
    const bp = await cap.call("blueprint.get");
    const c = bp.contributions.find(x => x.protocolId === "proto:allocator");
    const m = c ? bp.modules.find(x => x.id === c.moduleId) : null;
    return m?.meta?.specName ?? "unknown";
  }

  export async function runAndReflect(payload, cap) {
    const alloc = await cap.call("protocol.invoke", {
      protocolId: "proto:allocator",
      sessionId: cap.sessionId,
      payload: { requests: payload.requests, budget: payload.budget },
    });
    const specName = await currentSpecName(cap);
    const history = (await cap.call("cell.get", { sessionId: cap.sessionId, name: "history" })) ?? [];
    const nextHistory = [...history, { genId: cap.genId, specName, requests: payload.requests, budget: payload.budget, alloc }];
    await cap.call("cell.set", { sessionId: cap.sessionId, name: "history", value: nextHistory });

    const starved = isStarved(payload.requests, payload.budget, alloc);
    const wasted = wastedBudget(payload.requests, payload.budget, alloc);
    const attempts = [];

    if (!cap.shadow) {
      if (starved) {
        const list = (await cap.call("cell.get", { sessionId: cap.sessionId, name: "starvationCandidates" })) ?? [];
        for (const cand of list) {
          const outcome = await cap.call("evolve", { blueprint: await buildNextBlueprint(cand, cap) });
          attempts.push({
            candidateId: cand.id,
            targetSpec: cand.spec.specName,
            stage: outcome.stage,
            ok: outcome.ok,
            genId: outcome.genId,
            reason: outcome.reason ? String(outcome.reason).split("\\n")[0] : undefined,
          });
          if (outcome.ok) break;
        }
      } else if (wasted > 0) {
        const list = (await cap.call("cell.get", { sessionId: cap.sessionId, name: "wasteCandidates" })) ?? [];
        for (const cand of list) {
          const outcome = await cap.call("evolve", { blueprint: await buildNextBlueprint(cand, cap) });
          attempts.push({
            candidateId: cand.id,
            targetSpec: cand.spec.specName,
            stage: outcome.stage,
            ok: outcome.ok,
            genId: outcome.genId,
            reason: outcome.reason ? String(outcome.reason).split("\\n")[0] : undefined,
          });
          if (outcome.ok) break;
        }
      }
    }

    return {
      genId: cap.genId,
      specName,
      alloc,
      starved,
      wasted,
      historyLen: nextHistory.length,
      attempts,
    };
  }

  /** Direct single-candidate proposal helper (for Ratchet 2 & regression probes). */
  export async function proposeCandidate(candidate, cap) {
    const nextBp = await buildNextBlueprint(candidate, cap);
    return await cap.call("evolve", { blueprint: nextBp });
  }
`;

export function buildRatchetBlueprint(cand: RatchetCandidate): Blueprint {
  return {
    modules: [
      { id: "agent", caps: ["cap:state-read", "cap:state-write", EVOLVE_CAP], source: RATCHET_AGENT_SOURCE },
      {
        id: cand.id,
        caps: [],
        lang: "ts",
        source: cand.sourceTs,
        meta: {
          specName: cand.spec.specName,
          specDfy: cand.spec.specDfy,
          proofDfy: cand.proofDfy,
        },
      },
    ],
    protocols: [
      { id: "proto:allocator", owner: "agent", policy: "unique" },
    ],
    contributions: [
      {
        id: "allocator-impl",
        protocolId: "proto:allocator",
        owner: cand.id,
        priority: 100,
        moduleId: cand.id,
        exportName: "allocate",
      },
    ],
  };
}

interface TurnResult {
  genId: number;
  specName: string;
  alloc: number[];
  starved: boolean;
  wasted: number;
  historyLen: number;
  attempts: Array<{
    candidateId: string;
    targetSpec: string;
    stage: string;
    ok: boolean;
    genId?: number;
    reason?: string;
  }>;
}

async function main() {
  console.log("=== Theseus — Proof-Carrying Specification Ratcheting Demo (P0 -> P1 -> P2) ===\n");
  const vessel = new Vessel(buildRatchetBlueprint(CAND_GREEDY_P0), {
    preBootGate: createRatchetPreBootGate(),
    shadowGate: createRatchetShadowGate(),
  });
  await vessel.boot();
  try {
  console.log(`Gen 0 booted: spec=${getActiveSpecMeta(vessel).specName} (greedy)`);

  vessel.writeCell(1, "starvationCandidates", [CAND_EQUAL_SHARE_P0]);
  vessel.writeCell(1, "wasteCandidates", [CAND_EQUAL_SHARE_P1, CAND_GREEDY_P1, CAND_WATERFILL_P1]);

  // Turn 1: Starvation on Gen 0 -> evolve code under P0 to equal-share-v3
  const t1 = await vessel.runStep<TurnResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  if (!t1.ok) throw new Error(t1.error);
  console.log(
    `\nTurn 1 (Gen ${t1.value.genId}, ${t1.value.specName}): [10,10,10],12 -> ${JSON.stringify(t1.value.alloc)} starved=${t1.value.starved}`,
  );
  for (const a of t1.value.attempts) {
    console.log(`  - proposed ${a.candidateId} (${a.targetSpec}): ${a.stage} ok=${a.ok}${a.genId !== undefined ? ` gen=${a.genId}` : ""}`);
  }

  // Turn 2: Same workload now fair under Gen 1 (still P0)
  const t2 = await vessel.runStep<TurnResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  if (!t2.ok) throw new Error(t2.error);
  console.log(
    `\nTurn 2 (Gen ${t2.value.genId}, ${t2.value.specName}): [10,10,10],12 -> ${JSON.stringify(t2.value.alloc)} starved=${t2.value.starved} wasted=${t2.value.wasted}`,
  );

  // Turn 3: Asymmetric workload exposes 6 wasted units under P0 -> Ratchet 1 (P0 -> P1:work-conserving)!
  const t3 = await vessel.runStep<TurnResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [1, 1, 10], budget: 12 },
  ).promise;
  if (!t3.ok) throw new Error(t3.error);
  console.log(
    `\nTurn 3 (Gen ${t3.value.genId}, ${t3.value.specName}): [1,1,10],12 -> ${JSON.stringify(t3.value.alloc)} wasted=${t3.value.wasted} -> ratcheting P0 -> P1`,
  );
  for (const a of t3.value.attempts) {
    console.log(`  - proposed ${a.candidateId} (${a.targetSpec}): ${a.stage} ok=${a.ok}${a.genId !== undefined ? ` gen=${a.genId}` : ""}`);
    if (a.reason) console.log(`    reason: ${a.reason}`);
  }

  // Ratchet 2: Promote empirical fairness into a formal universal obligation (P1 -> P2:maxmin-ef1)!
  const r2 = await vessel.runStep<{ ok: boolean; stage: string; genId?: number; reason?: string }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    CAND_WATERFILL_P2,
  ).promise;
  if (!r2.ok) throw new Error(r2.error);
  console.log(
    `\nRatchet 2 (P1 -> ${CAND_WATERFILL_P2.spec.specName}): stage=${r2.value.stage} ok=${r2.value.ok} gen=${r2.value.genId}`,
  );

  // Turn 4: Asymmetric workload now allocates all 12 units with formal P2 guarantees
  const t4 = await vessel.runStep<TurnResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [1, 1, 10], budget: 12 },
  ).promise;
  if (!t4.ok) throw new Error(t4.error);
  console.log(
    `\nTurn 4 (Gen ${t4.value.genId}, ${t4.value.specName}): [1,1,10],12 -> ${JSON.stringify(t4.value.alloc)} wasted=${t4.value.wasted}`,
  );

  // Attempted regressions under active P2 (all rejected before any Worker boots!)
  console.log(`\nAttempted regressions while active spec is ${getActiveSpecMeta(vessel).specName}:`);
  for (const bad of [CAND_DOWNGRADE_TO_P0, CAND_DOWNGRADE_TO_P1, CAND_VACUOUS_FALSE, CAND_BRACE_ESCAPE]) {
    const res = await vessel.runStep<{ ok: boolean; stage: string; reason?: string }>(
      1,
      { moduleId: "agent", exportName: "proposeCandidate" },
      bad,
    ).promise;
    if (!res.ok) throw new Error(res.error);
    const line1 = res.value.reason ? String(res.value.reason).split("\n")[0] : "";
    console.log(`  - ${bad.id} (${bad.spec.specName}): ${res.value.stage} | ${line1}`);
  }

  // Host-only multi-hop rollback: Gen 5 (P2) -> Gen 4 (P1) -> Gen 0 (Root P0), skipping reclaimed Gen 1
  vessel.rollback();
  console.log(
    `\nAfter host rollback hop 1: activeGen=${vessel.getActiveGenId()} spec=${getActiveSpecMeta(vessel).specName}`,
  );
  vessel.rollback();
  const t5 = await vessel.runStep<TurnResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [1, 1, 10], budget: 12 },
  ).promise;
  if (!t5.ok) throw new Error(t5.error);
  console.log(
    `After host rollback hop 2 (unbrickable Gen 0): Gen ${t5.value.genId} (${t5.value.specName}) [1,1,10],12 -> ${JSON.stringify(t5.value.alloc)} historyLen=${t5.value.historyLen}`,
  );
  } finally {
    await vessel.shutdown();
  }
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
