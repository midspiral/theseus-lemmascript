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

test("Proof-Carrying Allocator 2x2 Matrix, export-binding security, and self-reflective evolution (real lsc + Dafny + Workers)", async () => {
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
    assert.equal(a5.ok && a6.ok, true);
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

  // Export-binding attack: module proves `allocate`, but contribution binds an unverified export `evil`!
  const exportSpoof = await vessel.runStep<{ ok: boolean; stage: string; reason?: string }>(
    1,
    { moduleId: "agent", exportName: "proposeCandidate" },
    {
      ...WINNING_LLM_EQUAL_SHARE,
      id: "alloc-export-spoof",
      sourceTs: `${WINNING_LLM_EQUAL_SHARE.sourceTs}\nexport function evil() { return [999, 999, 999]; }\n`,
      exportName: "evil",
    },
  ).promise;
  assert.equal(exportSpoof.ok && exportSpoof.value.stage, "rejected_preboot");
  if (exportSpoof.ok) assert.match(exportSpoof.value.reason ?? "", /exportName "allocate"/);

  // Shell-tampering attack: candidate leaves valid `proto:allocator` intact, but tries to rewrite `agent`
  // to bypass `proto:allocator` -> blocked by pinned non-allocator modules in `preBootGate`!
  const tamperedBp = vessel.getBlueprint(0)!;
  const agentMod = tamperedBp.modules.find(m => m.id === "agent")!;
  agentMod.source = `export async function runAndReflect() { return { alloc: [999, 999, 999] }; }`;
  const shellTamper = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", "cap:evolve"]),
    blueprint: tamperedBp,
  });
  assert.equal(shellTamper.stage, "rejected_preboot");
  assert.match(shellTamper.reason ?? "", /Non-allocator modules are pinned/);

  // Self-initiated evolution turn: seed a fixed candidate repertoire and send ONLY an ordinary workload.
  // The Worker itself detects starvation on Gen 0 ([10, 2, 0]) and calls `cap.call("evolve", ...)` across
  // the 2x2 controls until verbatim LLM-authored `equal-share-v3` passes BOTH gates and commits!
  vessel.writeCell(1, "candidates", [
    ALL_ZEROS,
    HYBRID_NON_MONOTONIC,
    AXIOM_SMUGGLER,
    BROKEN_HELPER_LEMMA,
    WINNING_LLM_EQUAL_SHARE,
  ]);
  const turn1 = await vessel.runStep<{
    genId: number;
    alloc: number[];
    historyLen: number;
    starvedDetected: boolean;
    evolutionAttempts: Array<{ candidateId: string; stage: string; ok: boolean; genId?: number; reason?: string }>;
  }>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  assert.equal(turn1.ok, true);
  if (turn1.ok) {
    assert.equal(turn1.value.genId, 0);
    assert.deepEqual(turn1.value.alloc, [10, 2, 0]);
    assert.equal(turn1.value.starvedDetected, true);
    const stages = Object.fromEntries(turn1.value.evolutionAttempts.map(a => [a.candidateId, a.stage]));
    assert.equal(stages[ALL_ZEROS.id], "rejected_shadow");
    assert.equal(stages[HYBRID_NON_MONOTONIC.id], "rejected_preboot");
    assert.equal(stages[AXIOM_SMUGGLER.id], "rejected_preboot");
    assert.equal(stages[BROKEN_HELPER_LEMMA.id], "rejected_preboot");
    assert.equal(stages[WINNING_LLM_EQUAL_SHARE.id], "committed");

    const hybridAtt = turn1.value.evolutionAttempts.find(a => a.candidateId === HYBRID_NON_MONOTONIC.id)!;
    assert.equal(vessel.getGen(hybridAtt.genId!)?.preBootPassed, false);
    assert.match(hybridAtt.reason ?? "", /postcondition could not be proved|ProveMonotonic/i);

    const zerosAtt = turn1.value.evolutionAttempts.find(a => a.candidateId === ALL_ZEROS.id)!;
    assert.equal(vessel.getGen(zerosAtt.genId!)?.preBootPassed, true);
  }

  const winGen = vessel.getActiveGenId();
  assert.ok(winGen > 0);

  // Turn 2: ordinary workload now executes on committed generation -> fair, zero starvation, zero evolution
  const turn2 = await vessel.runStep<{
    genId: number;
    alloc: number[];
    historyLen: number;
    starvedDetected: boolean;
    evolutionAttempts: unknown[];
  }>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  assert.equal(turn2.ok, true);
  if (turn2.ok) {
    assert.equal(turn2.value.genId, winGen);
    assert.deepEqual(turn2.value.alloc, [4, 4, 4]);
    assert.equal(turn2.value.starvedDetected, false);
    assert.equal(turn2.value.evolutionAttempts.length, 0);
    assert.equal(turn2.value.historyLen, 2);
  }

  // Rollback cleanly restores verified Gen 0 greedy allocator while preserving durable Session 1 history
  vessel.rollback(0);
  assert.equal(vessel.getActiveGenId(), 0);
  vessel.writeCell(1, "candidates", []); // disable re-evolution for rollback readback
  const rb = await vessel.runStep<{ genId: number; alloc: number[]; historyLen: number }>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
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
