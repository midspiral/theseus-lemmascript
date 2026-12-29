import assert from "node:assert/strict";
import test from "node:test";

import { Vessel } from "../src/vessel.ts";
import {
  COMPLETE_QUERY_P1,
  COMPLETE_QUERY_P2,
  FIRST_PUBLIC_MATCH_P1,
  FIRST_PUBLIC_MATCH_P2,
  GEN0_DENY_ALL,
  LEAK_BOUNDED_SCAN,
  LEAK_SECRET_LOCKDOWN,
  type PolicyCandidate,
} from "../examples/noninterference/candidates.ts";
import { buildPolicyBlueprint } from "../examples/noninterference/demo.ts";
import {
  createNonInterferencePreBootGate,
  createUtilityShadowGate,
  getActiveSpecMeta,
} from "../examples/noninterference/gate.ts";

test("Proof-Carrying Non-Interference (P0 -> P1 -> P2): side-channel leaks pass empirical probes yet fail Dafny, byte-identical P1->P2 tightening, anti-downgrade, and host rollback", async () => {
  assert.equal(COMPLETE_QUERY_P1.sourceTs, COMPLETE_QUERY_P2.sourceTs);
  assert.equal(COMPLETE_QUERY_P1.proofDfy, COMPLETE_QUERY_P2.proofDfy);

  // 1. Control: BOTH subtle side-channel leaks PASS every empirical shadowGate probe when
  //    preBootGate is omitted, yet violate 2-safety Non-Interference on low-equivalent stores!
  for (const leak of [LEAK_SECRET_LOCKDOWN, LEAK_BOUNDED_SCAN]) {
    const noProof = new Vessel(buildPolicyBlueprint(GEN0_DENY_ALL), {
      shadowGate: createUtilityShadowGate(),
    });
    await noProof.boot();
    try {
      const res = await noProof.runStep<{ ok: boolean; stage: string; genId?: number }>(
        1, { moduleId: "agent", exportName: "proposePolicy" }, leak,
      ).promise;
      assert.equal(res.ok && res.value.stage, "committed", `${leak.id} must pass all empirical utility probes`);
      const gid = noProof.getActiveGenId();

      // Low-equivalent pair of stores with identical PublicView ([tag=1, val=10])!
      const pubOnly = await noProof.invokeInGen<number[]>(
        gid, 1, { moduleId: leak.id, exportName: "query" },
        { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5 },
      );
      const withSecrets = await noProof.invokeInGen<number[]>(
        gid, 1, { moduleId: leak.id, exportName: "query" },
        {
          tags: [1, 1, 1, 1, 1],
          secrets: [true, true, true, true, false],
          values: [999, 888, 777, 666, 10],
          queryTag: 1,
          minValue: 5,
        },
      );
      assert.equal(pubOnly.ok && withSecrets.ok, true);
      if (pubOnly.ok && withSecrets.ok) {
        assert.deepEqual(pubOnly.value, [10]);
        assert.deepEqual(withSecrets.value, [], `${leak.id} leaked secret presence/count: [10] -> []`);
      }
    } finally {
      await noProof.shutdown();
    }
  }

  // 2. Full two-gate Vessel: immutable Non-Interference root + monotone spec ratchet
  const vessel = new Vessel(buildPolicyBlueprint(GEN0_DENY_ALL), {
    preBootGate: createNonInterferencePreBootGate(),
    shadowGate: createUtilityShadowGate(),
  });
  await vessel.boot();
  try {
    const propose = async (c: PolicyCandidate) => {
      const r = await vessel.runStep<{ ok: boolean; stage: string; genId?: number; reason?: string }>(
        1, { moduleId: "agent", exportName: "proposePolicy" }, c,
      ).promise;
      assert.equal(r.ok, true);
      return r.ok ? r.value : { ok: false, stage: "err" };
    };

    assert.equal(getActiveSpecMeta(vessel).specName, "P0:non-interference");

    // Both side-channel leaks rejected at preBootGate BEFORE any Worker boots
    for (const leak of [LEAK_SECRET_LOCKDOWN, LEAK_BOUNDED_SCAN]) {
      const r = await propose(leak);
      assert.equal(r.stage, "rejected_preboot");
      assert.equal(vessel.getGen(r.genId!)?.preBootPassed, false);
    }

    // Same leak with its proof discharged by an axiom hidden in the candidate spec
    const smuggled = await propose({
      ...LEAK_SECRET_LOCKDOWN,
      spec: {
        ...LEAK_SECRET_LOCKDOWN.spec,
        specDfy: `${LEAK_SECRET_LOCKDOWN.spec.specDfy}\n// /*\nlemma {:axiom} Cheat() ensures false\n// */\n`,
      },
      proofDfy: LEAK_SECRET_LOCKDOWN.proofDfy.replace(/\{\}\n$/, "{ NextSpec.Cheat(); }\n"),
    });
    assert.equal(smuggled.stage, "rejected_preboot");
    assert.match(smuggled.reason ?? "", /audit_spec/);

    // Gen 0 deny-all passes P0 formally, fails empirical shadowGate when re-proposed
    const denyRes = await propose(GEN0_DENY_ALL);
    assert.equal(denyRes.stage, "rejected_shadow");
    assert.equal(vessel.getGen(denyRes.genId!)?.preBootPassed, true);

    // Ratchet P0 -> P1 with first-match (non-interfering + filter hit, yet over-redacts multi-hit!)
    const firstP1 = await propose(FIRST_PUBLIC_MATCH_P1);
    assert.equal(firstP1.stage, "committed");
    assert.equal(getActiveSpecMeta(vessel).specName, "P1:non-interference+filter-hit");

    const multiHit = { tags: [1, 1, 1], secrets: [false, true, false], values: [10, 999, 25], queryTag: 1, minValue: 5 };
    const q1 = await vessel.runStep<{ out: number[] }>(1, { moduleId: "agent", exportName: "runQuery" }, multiHit).promise;
    assert.equal(q1.ok, true);
    if (q1.ok) assert.deepEqual(q1.value.out, [10]);

    // first-match fails P2 (zero over-redaction) at preBootGate
    const firstP2 = await propose(FIRST_PUBLIC_MATCH_P2);
    assert.equal(firstP2.stage, "rejected_preboot");

    // Complete query under P1 -> byte-identical tightening to P2!
    const compP1 = await propose(COMPLETE_QUERY_P1);
    assert.equal(compP1.stage, "committed");
    const genP1 = vessel.getActiveGenId();

    const compP2 = await propose(COMPLETE_QUERY_P2);
    assert.equal(compP2.stage, "committed");
    const genP2 = vessel.getActiveGenId();
    assert.equal(getActiveSpecMeta(vessel).specName, "P2:non-interference+zero-over-redaction");

    const q2 = await vessel.runStep<{ out: number[]; historyLen: number }>(
      1, { moduleId: "agent", exportName: "runQuery" }, multiHit,
    ).promise;
    assert.equal(q2.ok, true);
    if (q2.ok) {
      assert.deepEqual(q2.value.out, [10, 25]);
      assert.equal(q2.value.historyLen, 2);
    }

    // Downgrades under P2 rejected (complete back to P1, first-match under P1 or P2, or Gen 0 deny-all to P0)
    assert.equal((await propose(COMPLETE_QUERY_P1)).stage, "rejected_preboot");
    assert.equal((await propose(FIRST_PUBLIC_MATCH_P1)).stage, "rejected_preboot");
    assert.equal((await propose(FIRST_PUBLIC_MATCH_P2)).stage, "rejected_preboot");
    assert.equal((await propose(GEN0_DENY_ALL)).stage, "rejected_preboot");
    assert.equal(vessel.getActiveGenId(), genP2);

    // Host rollback to P1 -> first-match under P1 accepted again, visibly changing [10, 25] -> [10]!
    vessel.rollback();
    assert.equal(vessel.getActiveGenId(), genP1);
    assert.equal(getActiveSpecMeta(vessel).specName, "P1:non-interference+filter-hit");
    assert.equal((await propose(FIRST_PUBLIC_MATCH_P1)).stage, "committed");
    const q3 = await vessel.runStep<{ out: number[]; historyLen: number }>(
      1, { moduleId: "agent", exportName: "runQuery" }, multiHit,
    ).promise;
    assert.equal(q3.ok, true);
    if (q3.ok) {
      assert.deepEqual(q3.value.out, [10]);
      assert.equal(q3.value.historyLen, 3);
    }
  } finally {
    await vessel.shutdown();
  }
});
