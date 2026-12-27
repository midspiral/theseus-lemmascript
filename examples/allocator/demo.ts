import { fileURLToPath } from "node:url";

import { Vessel } from "../../src/vessel.ts";
import { EVOLVE_CAP, type Blueprint } from "../../src/types.ts";
import {
  ALL_ZEROS,
  AXIOM_SMUGGLER,
  BRACE_ESCAPE,
  BROKEN_HELPER_LEMMA,
  EQUAL_SHARE_P1,
  EQUAL_SHARE_V3,
  GEN0_GREEDY,
  GREEDY_P1,
  HYBRID_NON_MONOTONIC,
  VACUOUS_FALSE,
  WATERFILL_P1,
  WATERFILL_P2,
  type AllocatorCandidate,
} from "./candidates.ts";
import { createAllocatorPreBootGate, createAllocatorShadowGate, getActiveSpecMeta } from "./proof-gate.ts";

/**
 * Unified Proof-Carrying Allocator & Specification Ratcheting Demo (zero edits to `src/`):
 *   1. Implementation reflection under fixed P0 (root): Gen 0 greedy starves -> Worker initiates
 *      `evolve` across 2x2 controls until `equal-share-v3` passes both gates.
 *   2. Specification reflection (P0 -> P1): `[1,1,10], 12 -> [1,1,4]` exposes 6 wasted units ->
 *      Worker ratchets active spec to `P1:work-conserving` and adopts `water-fill`.
 *   3. Pure specification tightening (P1 -> P2): byte-identical `water-fill` TS & proof under
 *      `P2:work-conserving+maxmin-ef1` changes ONLY the standard imposed on future replacements.
 *   4. Anti-downgrade vs. host-only rollback: resubmitting identical `water-fill` under `P1` is
 *      rejected while `P2` is active, then accepted again after host `rollback()` to `P1`.
 *
 * No LLM runs during this deterministic demo; the host seeds candidate repertoires in Session 1
 * state and drives P2 tightening explicitly to demonstrate the metalevel mechanism.
 */

const AGENT_SOURCE = `
  function isStarved(requests, budget, alloc) {
    const pos = requests.filter(r => r > 0).length;
    if (pos === 0 || budget < pos) return false;
    return requests.some((r, i) => r > 0 && (alloc[i] ?? 0) === 0);
  }

  function wastedBudget(requests, budget, alloc) {
    const totalReq = requests.reduce((a, b) => a + b, 0);
    return Math.max(0, Math.min(budget, totalReq) - alloc.reduce((a, b) => a + b, 0));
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

  async function tryRepertoire(cellName, cap) {
    const list = (await cap.call("cell.get", { sessionId: cap.sessionId, name: cellName })) ?? [];
    const attempts = [];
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
    return attempts;
  }

  export async function runAndReflect(payload, cap) {
    const alloc = await cap.call("protocol.invoke", {
      protocolId: "proto:allocator",
      sessionId: cap.sessionId,
      payload: { requests: payload.requests, budget: payload.budget },
    });
    const bp = await cap.call("blueprint.get");
    const c = bp.contributions.find(x => x.protocolId === "proto:allocator");
    const specName = (c ? bp.modules.find(m => m.id === c.moduleId)?.meta?.specName : null) ?? "P0:root";

    const history = (await cap.call("cell.get", { sessionId: cap.sessionId, name: "history" })) ?? [];
    const nextHistory = [...history, { genId: cap.genId, specName, requests: payload.requests, budget: payload.budget, alloc }];
    await cap.call("cell.set", { sessionId: cap.sessionId, name: "history", value: nextHistory });

    const starved = isStarved(payload.requests, payload.budget, alloc);
    const wasted = wastedBudget(payload.requests, payload.budget, alloc);
    let attempts = [];
    if (!cap.shadow) {
      if (starved) attempts = await tryRepertoire("starvationCandidates", cap);
      else if (wasted > 0) attempts = await tryRepertoire("wasteCandidates", cap);
    }

    return { genId: cap.genId, specName, alloc, starved, wasted, historyLen: nextHistory.length, attempts };
  }

  export async function proposeCandidate(candidate, cap) {
    return await cap.call("evolve", { blueprint: await buildNextBlueprint(candidate, cap) });
  }
`;

export function buildAllocatorBlueprint(cand: AllocatorCandidate): Blueprint {
  return {
    modules: [
      { id: "agent", caps: ["cap:state-read", "cap:state-write", EVOLVE_CAP], source: AGENT_SOURCE },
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
    protocols: [{ id: "proto:allocator", owner: "agent", policy: "unique" }],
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
  attempts: Array<{ candidateId: string; targetSpec: string; stage: string; ok: boolean; genId?: number; reason?: string }>;
}

async function main() {
  console.log("=== Theseus — Proof-Carrying Allocator & Specification Ratcheting Demo ===\n");
  const vessel = new Vessel(buildAllocatorBlueprint(GEN0_GREEDY), {
    preBootGate: createAllocatorPreBootGate(),
    shadowGate: createAllocatorShadowGate(),
  });
  await vessel.boot();
  try {
    console.log(`Gen 0 booted: spec=${getActiveSpecMeta(vessel).specName} (greedy)`);
    vessel.writeCell(1, "starvationCandidates", [
      ALL_ZEROS,
      HYBRID_NON_MONOTONIC,
      AXIOM_SMUGGLER,
      BROKEN_HELPER_LEMMA,
      EQUAL_SHARE_V3,
    ]);
    vessel.writeCell(1, "wasteCandidates", [EQUAL_SHARE_P1, GREEDY_P1, WATERFILL_P1]);

    // 1. Implementation reflection under fixed P0
    const t1 = await vessel.runStep<TurnResult>(
      1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [10, 10, 10], budget: 12 },
    ).promise;
    if (!t1.ok) throw new Error(t1.error);
    console.log(`\n1. Starvation on Gen ${t1.value.genId} (${t1.value.specName}): [10,10,10],12 -> ${JSON.stringify(t1.value.alloc)}`);
    for (const a of t1.value.attempts) {
      console.log(`   - ${a.candidateId} (${a.targetSpec}): ${a.stage}${a.genId !== undefined ? ` gen=${a.genId}` : ""}`);
    }

    // 2. Specification reflection (P0 -> P1) triggered by observed waste on [1,1,10], 12 -> [1,1,4]
    const t2 = await vessel.runStep<TurnResult>(
      1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [1, 1, 10], budget: 12 },
    ).promise;
    if (!t2.ok) throw new Error(t2.error);
    console.log(`\n2. Waste on Gen ${t2.value.genId} (${t2.value.specName}): [1,1,10],12 -> ${JSON.stringify(t2.value.alloc)} (wasted=${t2.value.wasted}) -> ratchet P0 -> P1`);
    for (const a of t2.value.attempts) {
      console.log(`   - ${a.candidateId} (${a.targetSpec}): ${a.stage}${a.genId !== undefined ? ` gen=${a.genId}` : ""}`);
    }

    // 3. Pure specification tightening (P1 -> P2): byte-identical water-fill TS & proof!
    const r2 = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
      1, { moduleId: "agent", exportName: "proposeCandidate" }, WATERFILL_P2,
    ).promise;
    if (!r2.ok) throw new Error(r2.error);
    console.log(`\n3. Pure spec tightening (P1 -> ${WATERFILL_P2.spec.specName}, identical water-fill TS & proof): ${r2.value.stage} gen=${r2.value.genId}`);

    const t3 = await vessel.runStep<TurnResult>(
      1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [1, 1, 10], budget: 12 },
    ).promise;
    if (!t3.ok) throw new Error(t3.error);
    console.log(`   Live under ${t3.value.specName}: [1,1,10],12 -> ${JSON.stringify(t3.value.alloc)} wasted=${t3.value.wasted}`);

    // 4. Anti-downgrade under P2 vs. host-only rollback to P1 & Gen 0
    console.log(`\n4. Regressions blocked under ${getActiveSpecMeta(vessel).specName}:`);
    for (const bad of [WATERFILL_P1, EQUAL_SHARE_V3, VACUOUS_FALSE, BRACE_ESCAPE]) {
      const res = await vessel.runStep<{ ok: boolean; stage: string }>(
        1, { moduleId: "agent", exportName: "proposeCandidate" }, bad,
      ).promise;
      if (!res.ok) throw new Error(res.error);
      console.log(`   - ${bad.id} (${bad.spec.specName}): ${res.value.stage}`);
    }

    vessel.rollback();
    console.log(`\n5. Host rollback -> Gen ${vessel.getActiveGenId()} (${getActiveSpecMeta(vessel).specName})`);
    const reP1 = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
      1, { moduleId: "agent", exportName: "proposeCandidate" }, WATERFILL_P1,
    ).promise;
    if (!reP1.ok) throw new Error(reP1.error);
    console.log(`   Resubmit identical water-fill under P1 after rollback: ${reP1.value.stage} gen=${reP1.value.genId}`);

    vessel.rollback(); // back to P1 anchor
    vessel.rollback(); // back to unbrickable Gen 0 (P0:root)
    const t4 = await vessel.runStep<TurnResult>(
      1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [1, 1, 10], budget: 12 },
    ).promise;
    if (!t4.ok) throw new Error(t4.error);
    console.log(`   Host rollback to unbrickable Gen ${t4.value.genId} (${t4.value.specName}): [1,1,10],12 -> ${JSON.stringify(t4.value.alloc)} historyLen=${t4.value.historyLen}`);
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
