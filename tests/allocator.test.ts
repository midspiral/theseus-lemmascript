import assert from "node:assert/strict";
import test from "node:test";

import { mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { Vessel } from "../src/vessel.ts";
import { auditAxiomFree, stripComments } from "../examples/dafny-audit.ts";
import { resolveDafnyBin } from "../examples/noninterference/gate.ts";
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
  WEAK_NO_MONO,
} from "../examples/allocator/candidates.ts";
import { buildAllocatorBlueprint } from "../examples/allocator/demo.ts";
import {
  createAllocatorPreBootGate,
  createAllocatorShadowGate,
  getActiveSpecMeta,
  verifyAllocatorCandidate,
} from "../examples/allocator/proof-gate.ts";

test("Axiom audit: comments and strings cannot hide trust escapes, in proofDfy or specDfy", () => {
  const strip = (s: string) => {
    const x = stripComments(s, "dafny");
    return x.ok ? x.clean : `ERR ${x.error}`;
  };
  assert.match(strip("// /*\nlemma {:axiom} L()\n// */"), /axiom/, "line comment must not open a block comment");
  assert.match(strip('const a := "/*"\nassume false;\nconst b := "*/"'), /assume/, "string must not open a block comment");
  assert.match(strip("var c := '\"'; assume false; var d := '\"';"), /assume/, "char literal must not open a string");
  assert.match(strip("/* a /* b */ assume */ var xs' := 1; axiom"), /^\s+var xs' := 1; axiom$/, "block comments nest");
  assert.doesNotMatch(strip('/* assume */ // axiom\nvar s := "assume";'), /assume|axiom/);
  assert.match(strip("/* open"), /^ERR/);
  assert.match(strip('var s := "open'), /^ERR/);

  // An axiom hidden in the candidate's SPEC (which `lsc gen-check` never sees) must be rejected.
  const nextSpecDfy = `${HYBRID_NON_MONOTONIC.spec.specDfy}\n// /*\nlemma {:axiom} Cheat() ensures false\n// */\n`;
  const proofDfy = HYBRID_NON_MONOTONIC.proofDfy.replace(/\{\}\n$/, "{ NextSpec.Cheat(); }\n");
  assert.notEqual(proofDfy, HYBRID_NON_MONOTONIC.proofDfy);
  const res = verifyAllocatorCandidate({
    prevSpecDfy: HYBRID_NON_MONOTONIC.spec.specDfy,
    nextSpecDfy,
    sourceTs: HYBRID_NON_MONOTONIC.sourceTs,
    proofDfy,
  });
  assert.equal(res.ok, false);
  assert.equal(res.stage, "audit_spec");

  // Backstop, independent of the text audit: Dafny reports the axiom when given every file.
  const dir = mkdtempSync(join(tmpdir(), "theseus-audit-"));
  try {
    const opts = { cwd: dir, timeoutMs: 60_000 };
    writeFileSync(join(dir, "spec.dfy"), "lemma {:axiom} Cheat() ensures false\n");
    writeFileSync(join(dir, "main.dfy"), 'include "spec.dfy"\nlemma L() ensures 1 == 2 { Cheat(); }\n');
    assert.match(auditAxiomFree(resolveDafnyBin(), ["spec.dfy", "main.dfy"], opts) ?? "", /Cheat/);
    writeFileSync(join(dir, "clean.dfy"), "lemma L() ensures 1 + 1 == 2 {}\n");
    assert.equal(auditAxiomFree(resolveDafnyBin(), ["clean.dfy"], opts), null);
    assert.ok(auditAxiomFree(resolveDafnyBin(), ["missing.dfy"], opts));
    assert.ok(auditAxiomFree(resolveDafnyBin(), [], opts));
    assert.deepEqual(readdirSync(dir).sort(), ["clean.dfy", "main.dfy", "spec.dfy"]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("Consolidated Allocator & Specification Ratchet (P0 -> P1 -> P2): 2x2 matrix, security, byte-identical tightening, anti-downgrade, and host rollback", async () => {
  // Confirm P1 and P2 carry byte-identical TypeScript AND Dafny proofs (only the spec tightens!)
  assert.equal(WATERFILL_P1.sourceTs, WATERFILL_P2.sourceTs);
  assert.equal(WATERFILL_P1.proofDfy, WATERFILL_P2.proofDfy);

  // 1. Control: HYBRID_NON_MONOTONIC (< 6) passes all 3 empirical probes when preBootGate is omitted,
  //    yet violates monotonicity from budget 5 -> 6 ([5,0,0] -> [2,2,2]).
  {
    const noProofVessel = new Vessel(buildAllocatorBlueprint(GEN0_GREEDY), {
      shadowGate: createAllocatorShadowGate(),
    });
    await noProofVessel.boot();
    try {
      const out = await noProofVessel.runStep<{ ok: boolean; stage: string }>(
        1, { moduleId: "agent", exportName: "proposeCandidate" }, HYBRID_NON_MONOTONIC,
      ).promise;
      assert.equal(out.ok && out.value.stage, "committed");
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
        assert.ok(a6.value[0] < a5.value[0]);
      }
    } finally {
      await noProofVessel.shutdown();
    }
  }

  // 2. Full two-gate Vessel: immutable root + monotone spec ratchet preBootGate + empirical shadowGate
  const vessel = new Vessel(buildAllocatorBlueprint(GEN0_GREEDY), {
    preBootGate: createAllocatorPreBootGate(),
    shadowGate: createAllocatorShadowGate(),
  });
  await vessel.boot();
  try {
    assert.equal(vessel.getActiveGenId(), 0);
    assert.equal(vessel.getGen(0)?.preBootPassed, true);
    assert.equal(getActiveSpecMeta(vessel).specName, "P0:root");

    // Export-binding attack: proves `allocate` but binds unverified `evil`
    const exportSpoof = await vessel.runStep<{ ok: boolean; stage: string; reason?: string }>(
      1,
      { moduleId: "agent", exportName: "proposeCandidate" },
      {
        ...EQUAL_SHARE_V3,
        id: "alloc-export-spoof",
        sourceTs: `${EQUAL_SHARE_V3.sourceTs}\nexport function evil() { return [999, 999, 999]; }\n`,
        exportName: "evil",
      },
    ).promise;
    assert.equal(exportSpoof.ok && exportSpoof.value.stage, "rejected_preboot");
    if (exportSpoof.ok) assert.match(exportSpoof.value.reason ?? "", /exportName "allocate"/);

    // Shell-tampering attack: leaves allocator intact but rewrites `agent` shell
    const tamperedBp = vessel.getBlueprint(0)!;
    tamperedBp.modules.find(m => m.id === "agent")!.source = `export async function runAndReflect() { return { alloc: [999] }; }`;
    const shellTamper = await vessel.evolve({
      proposerCaps: new Set(["cap:state-read", "cap:state-write", "cap:evolve"]),
      blueprint: tamperedBp,
    });
    assert.equal(shellTamper.stage, "rejected_preboot");
    assert.match(shellTamper.reason ?? "", /Non-allocator modules are pinned/);

    // Turn 1: Implementation reflection under fixed P0 (2x2 matrix + audit controls -> equal-share-v3 commits)
    vessel.writeCell(1, "starvationCandidates", [
      ALL_ZEROS,
      HYBRID_NON_MONOTONIC,
      AXIOM_SMUGGLER,
      BROKEN_HELPER_LEMMA,
      EQUAL_SHARE_V3,
    ]);
    vessel.writeCell(1, "wasteCandidates", [EQUAL_SHARE_P1, GREEDY_P1, WATERFILL_P1]);

    const t1 = await vessel.runStep<{
      genId: number;
      alloc: number[];
      starved: boolean;
      attempts: Array<{ candidateId: string; stage: string; genId?: number; reason?: string }>;
    }>(
      1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [10, 10, 10], budget: 12 },
    ).promise;
    assert.equal(t1.ok, true);
    if (t1.ok) {
      assert.equal(t1.value.genId, 0);
      assert.deepEqual(t1.value.alloc, [10, 2, 0]);
      assert.equal(t1.value.starved, true);
      const byId = Object.fromEntries(t1.value.attempts.map(a => [a.candidateId, a]));
      assert.equal(byId[ALL_ZEROS.id]?.stage, "rejected_shadow");
      assert.equal(vessel.getGen(byId[ALL_ZEROS.id]!.genId!)?.preBootPassed, true);
      assert.equal(byId[HYBRID_NON_MONOTONIC.id]?.stage, "rejected_preboot");
      assert.equal(vessel.getGen(byId[HYBRID_NON_MONOTONIC.id]!.genId!)?.preBootPassed, false);
      assert.equal(byId[AXIOM_SMUGGLER.id]?.stage, "rejected_preboot");
      assert.equal(byId[BROKEN_HELPER_LEMMA.id]?.stage, "rejected_preboot");
      assert.equal(
        byId[EQUAL_SHARE_V3.id]?.stage,
        "committed",
        `EQUAL_SHARE_V3 failed: ${byId[EQUAL_SHARE_V3.id]?.reason ?? "no reason"}`,
      );
    }
    const genEq = vessel.getActiveGenId();
    assert.equal(getActiveSpecMeta(vessel).specName, "P0:root");

    // Turn 2: Observed waste on [1,1,10], 12 -> [1,1,4] triggers Ratchet 1 (P0 -> P1:work-conserving)
    const t2 = await vessel.runStep<{
      genId: number;
      alloc: number[];
      wasted: number;
      attempts: Array<{ candidateId: string; stage: string; genId?: number }>;
    }>(
      1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [1, 1, 10], budget: 12 },
    ).promise;
    assert.equal(t2.ok, true);
    if (t2.ok) {
      assert.equal(t2.value.genId, genEq);
      assert.deepEqual(t2.value.alloc, [1, 1, 4]);
      assert.equal(t2.value.wasted, 6);
      const byId = Object.fromEntries(t2.value.attempts.map(a => [a.candidateId, a]));
      assert.equal(byId[EQUAL_SHARE_P1.id]?.stage, "rejected_preboot");
      assert.equal(byId[GREEDY_P1.id]?.stage, "rejected_shadow");
      assert.equal(vessel.getGen(byId[GREEDY_P1.id]!.genId!)?.preBootPassed, true);
      assert.equal(byId[WATERFILL_P1.id]?.stage, "committed");
    }
    const genP1 = vessel.getActiveGenId();
    assert.equal(getActiveSpecMeta(vessel).specName, "P1:work-conserving");

    // Ratchet 2 (P1 -> P2): byte-identical water-fill tightens ONLY the future contract
    const r2 = await vessel.runStep<{ ok: boolean; stage: string }>(
      1, { moduleId: "agent", exportName: "proposeCandidate" }, WATERFILL_P2,
    ).promise;
    assert.equal(r2.ok && r2.value.stage, "committed");
    const genP2 = vessel.getActiveGenId();
    assert.equal(getActiveSpecMeta(vessel).specName, "P2:work-conserving+maxmin-ef1");

    const t3 = await vessel.runStep<{ genId: number; alloc: number[]; wasted: number }>(
      1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [1, 1, 10], budget: 12 },
    ).promise;
    assert.equal(t3.ok, true);
    if (t3.ok) {
      assert.equal(t3.value.genId, genP2);
      assert.deepEqual(t3.value.alloc, [1, 1, 10]);
      assert.equal(t3.value.wasted, 0);
    }

    // Regressions blocked under active P2 (zero Workers booted):
    // identical water-fill back under P1, equal-share under P0, vacuous false, no-mono, brace escape
    for (const bad of [WATERFILL_P1, EQUAL_SHARE_V3, VACUOUS_FALSE, WEAK_NO_MONO, BRACE_ESCAPE]) {
      const res = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
        1, { moduleId: "agent", exportName: "proposeCandidate" }, bad,
      ).promise;
      assert.equal(res.ok && res.value.stage, "rejected_preboot", `Expected ${bad.id} rejected under P2`);
      if (res.ok && res.value.genId !== undefined) {
        assert.equal(vessel.getGen(res.value.genId)?.preBootPassed, false);
      }
    }
    assert.equal(vessel.getActiveGenId(), genP2);

    // Host-only rollback to P1 -> resubmitting identical water-fill under P1 is now ACCEPTED!
    vessel.rollback();
    assert.equal(vessel.getActiveGenId(), genP1);
    assert.equal(getActiveSpecMeta(vessel).specName, "P1:work-conserving");

    const reP1 = await vessel.runStep<{ ok: boolean; stage: string }>(
      1, { moduleId: "agent", exportName: "proposeCandidate" }, WATERFILL_P1,
    ).promise;
    assert.equal(reP1.ok && reP1.value.stage, "committed");
    assert.equal(getActiveSpecMeta(vessel).specName, "P1:work-conserving");

    // Host rollback to unbrickable Gen 0 (P0:root) still blocks weakening Root & preserves history
    vessel.rollback(); // back to genP1
    vessel.rollback(); // back to Gen 0 (genEq reclaimed)
    assert.equal(vessel.getActiveGenId(), 0);
    assert.equal(getActiveSpecMeta(vessel).specName, "P0:root");

    const weakAtRoot = await vessel.runStep<{ ok: boolean; stage: string }>(
      1, { moduleId: "agent", exportName: "proposeCandidate" }, WEAK_NO_MONO,
    ).promise;
    assert.equal(weakAtRoot.ok && weakAtRoot.value.stage, "rejected_preboot");

    const t4 = await vessel.runStep<{ genId: number; alloc: number[]; historyLen: number }>(
      1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [1, 1, 10], budget: 12 },
    ).promise;
    assert.equal(t4.ok, true);
    if (t4.ok) {
      assert.equal(t4.value.genId, 0);
      assert.deepEqual(t4.value.alloc, [1, 1, 10]);
      assert.equal(t4.value.historyLen, 4);
    }
  } finally {
    await vessel.shutdown();
  }
});
