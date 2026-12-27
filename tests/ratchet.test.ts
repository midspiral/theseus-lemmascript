import assert from "node:assert/strict";
import test from "node:test";

import { Vessel } from "../src/vessel.ts";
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
  CAND_WEAK_NO_MONO,
} from "../examples/ratchet/candidates.ts";
import { buildRatchetBlueprint } from "../examples/ratchet/demo.ts";
import {
  createRatchetPreBootGate,
  createRatchetShadowGate,
  getActiveSpecMeta,
} from "../examples/ratchet/ratchet-gate.ts";

test("Self-Strengthening Obligations (P0 -> P1 -> P2): monotone ratchet, constructive realizability, anti-downgrade, and host rollback", async () => {
  const vessel = new Vessel(buildRatchetBlueprint(CAND_GREEDY_P0), {
    preBootGate: createRatchetPreBootGate(),
    shadowGate: createRatchetShadowGate(),
  });
  await vessel.boot();
  try {
  assert.equal(vessel.getActiveGenId(), 0);
  assert.equal(getActiveSpecMeta(vessel).specName, "P0:root");

  // Seed repertoires for starvation (Gen 0) and budget waste (Gen 1)
  vessel.writeCell(1, "starvationCandidates", [CAND_EQUAL_SHARE_P0]);
  vessel.writeCell(1, "wasteCandidates", [CAND_EQUAL_SHARE_P1, CAND_GREEDY_P1, CAND_WATERFILL_P1]);

  // Turn 1: Gen 0 (P0, greedy) starves [10,10,10], 12 -> [10,2,0], evolves code to equal-share-v3 under P0
  const t1 = await vessel.runStep<{
    genId: number;
    specName: string;
    alloc: number[];
    starved: boolean;
    attempts: Array<{ candidateId: string; stage: string; ok: boolean; genId?: number }>;
  }>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  assert.equal(t1.ok, true);
  if (t1.ok) {
    assert.equal(t1.value.genId, 0);
    assert.deepEqual(t1.value.alloc, [10, 2, 0]);
    assert.equal(t1.value.starved, true);
    assert.equal(t1.value.attempts[0]?.stage, "committed");
  }
  const gen1 = vessel.getActiveGenId();
  assert.equal(gen1, 1);
  assert.equal(getActiveSpecMeta(vessel).specName, "P0:root");

  // Turn 2: [1,1,10], 12 -> [1,1,4] exposes 6 wasted units -> triggers Ratchet 1 (P0 -> P1:work-conserving)!
  //   - alloc-equal-share-p1: rejected_preboot (fails WorkConserving, no Worker booted)
  //   - alloc-greedy-p1:      passes preBootGate (greedy IS work-conserving!), rejected_shadow (starves [10,2,0])
  //   - alloc-waterfill-p1:   passes BOTH gates -> committed!
  const t2 = await vessel.runStep<{
    genId: number;
    specName: string;
    alloc: number[];
    wasted: number;
    attempts: Array<{ candidateId: string; stage: string; ok: boolean; genId?: number }>;
  }>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [1, 1, 10], budget: 12 },
  ).promise;
  assert.equal(t2.ok, true);
  if (t2.ok) {
    assert.equal(t2.value.genId, gen1);
    assert.deepEqual(t2.value.alloc, [1, 1, 4]);
    assert.equal(t2.value.wasted, 6);
    const byId = Object.fromEntries(t2.value.attempts.map(a => [a.candidateId, a]));
    assert.equal(byId[CAND_EQUAL_SHARE_P1.id]?.stage, "rejected_preboot");
    assert.equal(vessel.getGen(byId[CAND_EQUAL_SHARE_P1.id]!.genId!)?.preBootPassed, false);
    assert.equal(byId[CAND_GREEDY_P1.id]?.stage, "rejected_shadow");
    assert.equal(vessel.getGen(byId[CAND_GREEDY_P1.id]!.genId!)?.preBootPassed, true);
    assert.equal(byId[CAND_WATERFILL_P1.id]?.stage, "committed");
  }
  const genP1 = vessel.getActiveGenId();
  assert.equal(getActiveSpecMeta(vessel).specName, "P1:work-conserving");

  // Ratchet 2 (P1 -> P2): internalize Max-Min EF1 fairness directly into formal specification
  const r2 = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    CAND_WATERFILL_P2,
  ).promise;
  assert.equal(r2.ok && r2.value.stage, "committed");
  const genP2 = vessel.getActiveGenId();
  assert.ok(genP2 > genP1);
  assert.equal(getActiveSpecMeta(vessel).specName, "P2:work-conserving+maxmin-ef1");

  // Live execution under P2: [1,1,10], 12 -> [1,1,10] (zero waste, zero starvation)
  const t3 = await vessel.runStep<{ genId: number; specName: string; alloc: number[]; wasted: number }>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [1, 1, 10], budget: 12 },
  ).promise;
  assert.equal(t3.ok, true);
  if (t3.ok) {
    assert.equal(t3.value.genId, genP2);
    assert.equal(t3.value.specName, "P2:work-conserving+maxmin-ef1");
    assert.deepEqual(t3.value.alloc, [1, 1, 10]);
    assert.equal(t3.value.wasted, 0);
  }

  // --- Negative controls under active P2 (ALL rejected at preBootGate, zero Workers booted!) ---

  // 1. Downgrade P2 -> P0 (equal-share-v3) MUST FAIL StrengthensPrev
  const downP0 = await vessel.runStep<{ ok: boolean; stage: string; genId?: number; reason?: string }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    CAND_DOWNGRADE_TO_P0,
  ).promise;
  assert.equal(downP0.ok && downP0.value.stage, "rejected_preboot");
  if (downP0.ok) assert.equal(vessel.getGen(downP0.value.genId!)?.preBootPassed, false);

  // 2. Downgrade P2 -> P1 (even with water-fill!) MUST FAIL StrengthensPrev
  const downP1 = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    CAND_DOWNGRADE_TO_P1,
  ).promise;
  assert.equal(downP1.ok && downP1.value.stage, "rejected_preboot");
  if (downP1.ok) assert.equal(vessel.getGen(downP1.value.genId!)?.preBootPassed, false);

  // 3. Vacuous `false` spec (passes StrengthensPrev trivially!) MUST FAIL ImplSatisfiesNext
  const vacuous = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    CAND_VACUOUS_FALSE,
  ).promise;
  assert.equal(vacuous.ok && vacuous.value.stage, "rejected_preboot");
  if (vacuous.ok) assert.equal(vessel.getGen(vacuous.value.genId!)?.preBootPassed, false);

  // 4. Weakening Root by dropping Resource Monotonicity MUST FAIL StrengthensPrev & StrengthensRoot
  const weakMono = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    CAND_WEAK_NO_MONO,
  ).promise;
  assert.equal(weakMono.ok && weakMono.value.stage, "rejected_preboot");
  if (weakMono.ok) assert.equal(vessel.getGen(weakMono.value.genId!)?.preBootPassed, false);

  // 5. Module/brace escape inside specDfy MUST FAIL static audit before Dafny runs
  const escape = await vessel.runStep<{ ok: boolean; stage: string; reason?: string }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    CAND_BRACE_ESCAPE,
  ).promise;
  assert.equal(escape.ok && escape.value.stage, "rejected_preboot");
  if (escape.ok) assert.match(escape.value.reason ?? "", /Unbalanced braces|Forbidden Dafny/);

  // Active generation & spec remain intact at P2 after all 5 rejected attacks
  assert.equal(vessel.getActiveGenId(), genP2);
  assert.equal(getActiveSpecMeta(vessel).specName, "P2:work-conserving+maxmin-ef1");

  // Host-only rollback steps back to P1 first, then Gen 0 (Root P0), preserving history!
  vessel.rollback();
  assert.equal(vessel.getActiveGenId(), genP1);
  assert.equal(getActiveSpecMeta(vessel).specName, "P1:work-conserving");

  vessel.rollback(0);
  assert.equal(vessel.getActiveGenId(), 0);
  assert.equal(getActiveSpecMeta(vessel).specName, "P0:root");

  // Even after host rollback to Gen 0 (P0), immutable Root P0 still blocks dropping monotonicity!
  const weakAfterRollback = await vessel.runStep<{ ok: boolean; stage: string }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    CAND_WEAK_NO_MONO,
  ).promise;
  assert.equal(weakAfterRollback.ok && weakAfterRollback.value.stage, "rejected_preboot");

  // And Session 1 history survives intact through every ratchet and rollback
  const t4 = await vessel.runStep<{ genId: number; specName: string; alloc: number[]; historyLen: number }>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [1, 1, 10], budget: 12 },
  ).promise;
  assert.equal(t4.ok, true);
  if (t4.ok) {
    assert.equal(t4.value.genId, 0);
    assert.equal(t4.value.specName, "P0:root");
    assert.deepEqual(t4.value.alloc, [1, 1, 10]);
    assert.equal(t4.value.historyLen, 4);
  }

  } finally {
    await vessel.shutdown();
  }
});
