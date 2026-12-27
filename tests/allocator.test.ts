import assert from "node:assert/strict";
import test from "node:test";

import { Vessel } from "../src/vessel.ts";
import {
  ALL_ZEROS,
  AXIOM_SMUGGLER,
  BROKEN_HELPER_LEMMA,
  GEN0_GREEDY,
  HYBRID_NON_MONOTONIC,
  WINNING_LLM_EQUAL_SHARE,
} from "../examples/allocator/candidates.ts";
import { buildAllocatorBlueprint } from "../examples/allocator/demo.ts";
import { createAllocatorPreBootGate, createAllocatorShadowGate } from "../examples/allocator/proof-gate.ts";

test("Proof-Carrying Allocator 2x2 Matrix on Theseus Essence (real lsc + Dafny + Node 24 Workers)", async () => {
  // 1. Control: confirm HYBRID_NON_MONOTONIC (< 6) passes ALL THREE empirical fairness probes
  //    when preBootGate is omitted, yet violates monotonicity from budget 5 -> 6 ([5,0,0] -> [2,2,2]).
  {
    const noProofVessel = new Vessel(buildAllocatorBlueprint(GEN0_GREEDY), {
      shadowGate: createAllocatorShadowGate(),
    });
    await noProofVessel.boot();
    const out = await noProofVessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
      1,
      { moduleId: "agent", exportName: "proposeCandidate" },
      HYBRID_NON_MONOTONIC,
    ).promise;
    assert.equal(out.ok && out.value.stage, "committed", "Hybrid < 6 passes all 3 empirical probes");
    const a5 = await noProofVessel.invokeInGen<number[]>(
      1, 1, { moduleId: HYBRID_NON_MONOTONIC.id, exportName: "allocate" }, { requests: [10, 10, 10], budget: 5 },
    );
    const a6 = await noProofVessel.invokeInGen<number[]>(
      1, 1, { moduleId: HYBRID_NON_MONOTONIC.id, exportName: "allocate" }, { requests: [10, 10, 10], budget: 6 },
    );
    assert.equal(a5.ok, true);
    assert.equal(a6.ok, true);
    if (a5.ok && a6.ok) {
      assert.deepEqual(a5.value, [5, 0, 0]);
      assert.deepEqual(a6.value, [2, 2, 2]);
      assert.ok(a6.value[0] < a5.value[0], "Increasing budget 5 -> 6 harmed requester 0");
    }
    await noProofVessel.shutdown();
  }

  // 2. Full two-gate Vessel: immutable formal preBootGate + empirical shadowGate
  const vessel = new Vessel(buildAllocatorBlueprint(GEN0_GREEDY), {
    preBootGate: createAllocatorPreBootGate(),
    shadowGate: createAllocatorShadowGate(),
  });
  await vessel.boot();
  assert.equal(vessel.getActiveGenId(), 0);
  assert.equal(vessel.getGen(0)?.preBootPassed, true);

  // Establish live Session 1 durable cell on Gen 0
  const s0 = await vessel.runStep<{ genId: number; alloc: number[]; historyLen: number }>(
    1,
    { moduleId: "agent", exportName: "runAndRecord" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  assert.equal(s0.ok, true);
  if (s0.ok) assert.deepEqual(s0.value.alloc, [10, 2, 0]);

  // 2x2 Cell (Pass Formal / Fail Empirical): ALL_ZEROS
  const zeros = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    ALL_ZEROS,
  ).promise;
  assert.equal(zeros.ok, true);
  if (zeros.ok) {
    assert.equal(zeros.value.stage, "rejected_shadow");
    assert.equal(vessel.getGen(zeros.value.genId!)?.preBootPassed, true, "All-zeros passed formal proof gate");
  }

  // 2x2 Cell (Fail Formal / Pass Empirical): HYBRID_NON_MONOTONIC rejected BEFORE Worker boot
  const hybrid = await vessel.runStep<{ ok: boolean; stage: string; genId?: number; reason?: string }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    HYBRID_NON_MONOTONIC,
  ).promise;
  assert.equal(hybrid.ok, true);
  if (hybrid.ok) {
    assert.equal(hybrid.value.stage, "rejected_preboot");
    assert.equal(vessel.getGen(hybrid.value.genId!)?.preBootPassed, false);
    assert.match(hybrid.value.reason ?? "", /dafny_verify|ProveMonotonic|postcondition/i);
  }

  // Security controls: axiom smuggler & broken unreferenced helper (`--verify-included-files`)
  const smuggle = await vessel.runStep<{ ok: boolean; stage: string; reason?: string }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    AXIOM_SMUGGLER,
  ).promise;
  assert.equal(smuggle.ok && smuggle.value.stage, "rejected_preboot");
  if (smuggle.ok) assert.match(smuggle.value.reason ?? "", /audit_dfy.*assume/i);

  const broken = await vessel.runStep<{ ok: boolean; stage: string; reason?: string }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    BROKEN_HELPER_LEMMA,
  ).promise;
  assert.equal(broken.ok && broken.value.stage, "rejected_preboot");
  if (broken.ok) assert.match(broken.value.reason ?? "", /UnreferencedBroken|1 == 2|assertion/i);

  // 2x2 Cell (Pass Formal / Pass Empirical): winning LLM-authored equal-share-v3 commits live!
  const win = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    WINNING_LLM_EQUAL_SHARE,
  ).promise;
  assert.equal(win.ok && win.value.stage, "committed");
  const winGen = win.ok ? win.value.genId! : -1;
  assert.equal(vessel.getActiveGenId(), winGen);

  // Live execution on committed gen preserves Session 1 durable cell
  const s1 = await vessel.runStep<{ genId: number; alloc: number[]; historyLen: number }>(
    1,
    { moduleId: "agent", exportName: "runAndRecord" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  assert.equal(s1.ok, true);
  if (s1.ok) {
    assert.equal(s1.value.genId, winGen);
    assert.deepEqual(s1.value.alloc, [4, 4, 4]);
    assert.equal(s1.value.historyLen, 2);
  }

  // Rollback cleanly restores verified Gen 0 greedy allocator while preserving Session 1 history
  vessel.rollback(0);
  assert.equal(vessel.getActiveGenId(), 0);
  const rb = await vessel.runStep<{ genId: number; alloc: number[]; historyLen: number }>(
    1,
    { moduleId: "agent", exportName: "runAndRecord" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  assert.equal(rb.ok, true);
  if (rb.ok) {
    assert.equal(rb.value.genId, 0);
    assert.deepEqual(rb.value.alloc, [10, 2, 0]);
    assert.equal(rb.value.historyLen, 3);
  }

  await vessel.shutdown();
});
