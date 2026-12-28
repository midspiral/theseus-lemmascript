import { fileURLToPath } from "node:url";

import { Vessel } from "../../src/vessel.ts";
import { EVOLVE_CAP, type Blueprint } from "../../src/types.ts";
import {
  COMPLETE_QUERY_P1,
  COMPLETE_QUERY_P2,
  FIRST_PUBLIC_MATCH_P1,
  FIRST_PUBLIC_MATCH_P2,
  GEN0_DENY_ALL,
  LEAK_BOUNDED_SCAN,
  LEAK_SECRET_LOCKDOWN,
  type PolicyCandidate,
} from "./candidates.ts";
import { createNonInterferencePreBootGate, createUtilityShadowGate, getActiveSpecMeta } from "./gate.ts";

/**
 * Second domain on untouched `src/`: Proof-Carrying Non-Interference (`proto:query-policy`).
 *   1. Gen 0 (`deny-all`, `P0:non-interference`) blocks every public query.
 *   2. Two subtle side-channel leaks (`leak-secret-lockdown`, `leak-bounded-scan`) pass ALL
 *      empirical utility probes, yet fail 2-safety Non-Interference at `preBootGate` (0 Workers booted).
 *   3. `first-match` ratchets `P0 -> P1` (non-interfering + filter hit), locking out `deny-all`,
 *      yet over-redacts multi-hit public queries (`[10]` instead of `[10, 25]`).
 *   4. `complete` upgrades under `P1`, then byte-identical `complete` tightens `P1 -> P2`
 *      (zero over-redaction) — permanently locking out `first-match` and `P1` until host `rollback()`.
 */

const AGENT_SOURCE = `
  async function buildNextBlueprint(candidate, cap) {
    const bp = await cap.call("blueprint.get");
    const prevIds = new Set(bp.contributions.filter(c => c.protocolId === "proto:query-policy").map(c => c.moduleId));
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
        ...bp.contributions.filter(c => c.protocolId !== "proto:query-policy"),
        {
          id: "query-policy-impl",
          protocolId: "proto:query-policy",
          owner: candidate.id,
          priority: 100,
          moduleId: candidate.id,
          exportName: "query",
        },
      ],
    };
  }

  export async function runQuery(payload, cap) {
    const out = await cap.call("protocol.invoke", {
      protocolId: "proto:query-policy",
      sessionId: cap.sessionId,
      payload,
    });
    const history = (await cap.call("cell.get", { sessionId: cap.sessionId, name: "history" })) ?? [];
    const nextHistory = [...history, { genId: cap.genId, out }];
    await cap.call("cell.set", { sessionId: cap.sessionId, name: "history", value: nextHistory });
    return { genId: cap.genId, out, historyLen: nextHistory.length };
  }

  export async function proposePolicy(candidate, cap) {
    return await cap.call("evolve", { blueprint: await buildNextBlueprint(candidate, cap) });
  }
`;

export function buildPolicyBlueprint(cand: PolicyCandidate): Blueprint {
  return {
    modules: [
      { id: "agent", caps: ["cap:state-read", "cap:state-write", EVOLVE_CAP], source: AGENT_SOURCE },
      {
        id: cand.id,
        caps: [],
        lang: "ts",
        source: cand.sourceTs,
        meta: { specName: cand.spec.specName, specDfy: cand.spec.specDfy, proofDfy: cand.proofDfy },
      },
    ],
    protocols: [{ id: "proto:query-policy", owner: "agent", policy: "unique" }],
    contributions: [
      {
        id: "query-policy-impl",
        protocolId: "proto:query-policy",
        owner: cand.id,
        priority: 100,
        moduleId: cand.id,
        exportName: "query",
      },
    ],
  };
}

async function main() {
  console.log("=== Theseus — Proof-Carrying Non-Interference Demo (P0 -> P1 -> P2) ===\n");
  const vessel = new Vessel(buildPolicyBlueprint(GEN0_DENY_ALL), {
    preBootGate: createNonInterferencePreBootGate(),
    shadowGate: createUtilityShadowGate(),
  });
  await vessel.boot();
  try {
    const multiHit = {
      tags: [1, 1, 1],
      secrets: [false, true, false],
      values: [10, 999, 25],
      queryTag: 1,
      minValue: 5,
    };
    const propose = async (c: PolicyCandidate) => {
      const r = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
        1, { moduleId: "agent", exportName: "proposePolicy" }, c,
      ).promise;
      if (!r.ok) throw new Error(r.error);
      return r.value;
    };

    const q0 = await vessel.runStep<{ genId: number; out: number[] }>(1, { moduleId: "agent", exportName: "runQuery" }, multiHit).promise;
    if (!q0.ok) throw new Error(q0.error);
    console.log(`Gen 0 (${getActiveSpecMeta(vessel).specName}, deny-all): out=${JSON.stringify(q0.value.out)}`);

    console.log("\n1. Side-channel leaks pass empirical probes but are blocked by 2-safety Non-Interference:");
    for (const bad of [LEAK_SECRET_LOCKDOWN, LEAK_BOUNDED_SCAN]) {
      const r = await propose(bad);
      console.log(`   - ${bad.id}: ${r.stage} (0 Workers booted)`);
    }

    const r1 = await propose(FIRST_PUBLIC_MATCH_P1);
    const q1 = await vessel.runStep<{ genId: number; out: number[] }>(1, { moduleId: "agent", exportName: "runQuery" }, multiHit).promise;
    if (!q1.ok) throw new Error(q1.error);
    console.log(`\n2. Ratchet P0 -> ${getActiveSpecMeta(vessel).specName} (first-match): ${r1.stage} gen=${r1.genId} | out=${JSON.stringify(q1.value.out)} (over-redacts 25!)`);

    const rBadP2 = await propose(FIRST_PUBLIC_MATCH_P2);
    console.log(`   - first-match under P2: ${rBadP2.stage}`);

    const rCompP1 = await propose(COMPLETE_QUERY_P1);
    const rCompP2 = await propose(COMPLETE_QUERY_P2);
    const q2 = await vessel.runStep<{ genId: number; out: number[] }>(1, { moduleId: "agent", exportName: "runQuery" }, multiHit).promise;
    if (!q2.ok) throw new Error(q2.error);
    console.log(`\n3. Complete query under P1 (${rCompP1.stage} gen=${rCompP1.genId}) -> byte-identical tightening to P2 (${rCompP2.stage} gen=${rCompP2.genId}): out=${JSON.stringify(q2.value.out)}`);

    const rDownComp = await propose(COMPLETE_QUERY_P1);
    const rDownFirst = await propose(FIRST_PUBLIC_MATCH_P1);
    console.log(`\n4. Under P2, downgrades are locked out: complete(P1)=${rDownComp.stage}, first-match(P1)=${rDownFirst.stage}`);

    vessel.rollback();
    console.log(`5. Host rollback -> Gen ${vessel.getActiveGenId()} (${getActiveSpecMeta(vessel).specName})`);
    const rReFirst = await propose(FIRST_PUBLIC_MATCH_P1);
    const q3 = await vessel.runStep<{ genId: number; out: number[] }>(1, { moduleId: "agent", exportName: "runQuery" }, multiHit).promise;
    if (!q3.ok) throw new Error(q3.error);
    console.log(`   Re-admit first-match under P1 after host rollback: ${rReFirst.stage} gen=${rReFirst.genId} | out=${JSON.stringify(q3.value.out)} (visibly back from [10,25] -> [10]!)`);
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
