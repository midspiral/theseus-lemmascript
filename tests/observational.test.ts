import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { Vessel } from "../src/vessel.ts";
import { resolveDafnyBin } from "../examples/noninterference/gate.ts";
import {
  COMPLETE_PAD12_COST_NI,
  COMPLETE_PAD12_P3,
  COMPLETE_PAD8_ACCUM_P3,
  COMPLETE_PAD8_COST_NI,
  COMPLETE_PAD8_P3,
  COMPLETE_UNPADDED_P2_COST,
  COMPLETE_UNPADDED_P2_VALUE,
  SPEC_P2_COST_NI,
  SPEC_P3_FIXED_COST8,
  buildCostBlueprint,
  createCostPreBootGate,
  createCostShadowGate,
  getActiveCostMeta,
  proposeCostPolicy,
  runCostStep,
  type CostQueryInput,
  type CostQueryResult,
} from "../examples/observational/demo.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const OBS_REFLECTION_DFY = resolve(__dirname, "../examples/observational/observational_reflection.dfy");

test("Dafny Observational Reflection Theorems: enrichment breaks P2 immunity/maximality and P3 restores both (0 errors, axiom-free)", () => {
  const src = readFileSync(OBS_REFLECTION_DFY, "utf8");
  for (const line of src.split("\n")) {
    const code = line.replace(/\/\/.*$/, "");
    assert.equal(/\b(assume|axiom)\b/.test(code), false, `Forbidden assume/axiom in ${line}`);
  }
  const args = ["verify", "--verify-included-files", "--verification-time-limit", "20"];
  if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
  args.push(OBS_REFLECTION_DFY);
  const res = spawnSync(resolveDafnyBin(), args, { encoding: "utf8", timeout: 60_000 });
  const out = `${res.stdout ?? ""}\n${res.stderr ?? ""}`.trim();
  assert.equal(res.status, 0, `Dafny failed:\n${out}`);
  assert.match(out, /\b0 errors\b/, `Expected 0 errors:\n${out}`);
});

test("Observational Reflection on live Workers: unpadded cost leak, P2_CostNI evolution channel, P3_FixedCost8 immunity with live code swap, and rollback", async () => {
  // Confirm byte-identical P2_CostNI -> P3_FixedCost8 tightening AND distinct P3 accumulator code
  assert.equal(COMPLETE_PAD8_COST_NI.sourceTs, COMPLETE_PAD8_P3.sourceTs);
  assert.equal(COMPLETE_PAD8_COST_NI.proofDfy, COMPLETE_PAD8_P3.proofDfy);
  assert.notEqual(COMPLETE_PAD8_P3.sourceTs, COMPLETE_PAD8_ACCUM_P3.sourceTs);

  const sPub = { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5 };
  const sSec4 = { tags: [2, 2, 2, 1], secrets: [true, true, true, false], values: [99, 98, 97, 10], queryTag: 1, minValue: 5 };
  const multiPub = { tags: [1, 1], secrets: [false, false], values: [10, 25], queryTag: 1, minValue: 5 };
  const multiSec4 = { tags: [9, 1, 8, 1], secrets: [true, false, true, false], values: [500, 10, 777, 25], queryTag: 1, minValue: 5 };

  // 1 & 2. Unpadded P2_Value passes value-NI yet leaks secret count via cost; P2_CostNI blocks it
  {
    const v = new Vessel(buildCostBlueprint(COMPLETE_UNPADDED_P2_VALUE), {
      preBootGate: createCostPreBootGate(),
      shadowGate: createCostShadowGate(),
    });
    await v.boot();
    try {
      const qPub = await runCostStep(v, sPub);
      const qSec = await runCostStep(v, sSec4);
      assert.deepEqual(qPub.out, [10]);
      assert.deepEqual(qSec.out, [10]);
      assert.equal(qPub.cost, 1);
      assert.equal(qSec.cost, 4);

      const rUnpadded = await proposeCostPolicy(v, COMPLETE_UNPADDED_P2_COST);
      assert.equal(rUnpadded.stage, "rejected_preboot");
      assert.equal(v.getGen(rUnpadded.genId!)?.preBootPassed, false);

      const rPad8 = await proposeCostPolicy(v, COMPLETE_PAD8_COST_NI);
      assert.equal(rPad8.stage, "committed");
      assert.equal(getActiveCostMeta(v).specName, SPEC_P2_COST_NI.specName);

      // Downgrade back to value-only P2_Value is blocked at preBootGate
      assert.equal((await proposeCostPolicy(v, COMPLETE_UNPADDED_P2_VALUE)).stage, "rejected_preboot");
    } finally {
      await v.shutdown();
    }
  }

  // 3, 4 & 5. Cost evolution channel under P2_CostNI -> P3_FixedCost8 immunity + distinct swap -> rollback re-opening
  const runScenario = async (trace: CostQueryInput[]) => {
    const v = new Vessel(buildCostBlueprint(COMPLETE_UNPADDED_P2_VALUE), {
      preBootGate: createCostPreBootGate(),
      shadowGate: createCostShadowGate(),
    });
    await v.boot();
    try {
      assert.equal((await proposeCostPolicy(v, COMPLETE_PAD8_COST_NI)).stage, "committed");

      // Under P2_CostNI: secret-peeking trigger swaps pad8 -> pad12 (both individually cost-NI!)
      const p2CostObs: CostQueryResult[] = [];
      for (const step of trace) {
        const q = await runCostStep(v, step);
        p2CostObs.push({ out: q.out, cost: q.cost });
        if (step.tags.length > 3) {
          assert.equal((await proposeCostPolicy(v, COMPLETE_PAD12_COST_NI)).stage, "committed");
        }
      }

      // Restore pad8 under P2_CostNI, tighten byte-identically to P3_FixedCost8
      while (getActiveCostMeta(v).moduleId !== COMPLETE_PAD8_COST_NI.id) v.rollback();
      assert.equal((await proposeCostPolicy(v, COMPLETE_PAD8_P3)).stage, "committed");
      assert.equal(getActiveCostMeta(v).specName, SPEC_P3_FIXED_COST8.specName);

      // Under P3_FixedCost8: pad12 is blocked (both under P3 and as downgrade to P2_CostNI)
      assert.equal((await proposeCostPolicy(v, COMPLETE_PAD12_P3)).stage, "rejected_preboot");
      assert.equal((await proposeCostPolicy(v, COMPLETE_PAD12_COST_NI)).stage, "rejected_preboot");

      // Under P3_FixedCost8: secret-peeking trigger swaps live code pad8-rec -> pad8-accum,
      // yet (out, cost) stays identical!
      const p3Obs: CostQueryResult[] = [];
      const p3Modules: string[] = [];
      for (const step of trace) {
        const q = await runCostStep(v, step);
        p3Obs.push({ out: q.out, cost: q.cost });
        p3Modules.push(getActiveCostMeta(v, q.genId).moduleId);
        if (step.tags.length > 3) {
          assert.equal((await proposeCostPolicy(v, COMPLETE_PAD8_ACCUM_P3)).stage, "committed");
        }
      }
      p3Modules.push(getActiveCostMeta(v).moduleId);

      // Host rollback off P3_FixedCost8 back to P2_CostNI restores cost-axis latitude
      while (getActiveCostMeta(v).specName === SPEC_P3_FIXED_COST8.specName) v.rollback();
      if (getActiveCostMeta(v).specName !== SPEC_P2_COST_NI.specName) {
        assert.equal((await proposeCostPolicy(v, COMPLETE_PAD8_COST_NI)).stage, "committed");
      }
      const rbObs: CostQueryResult[] = [];
      for (const step of trace) {
        const q = await runCostStep(v, step);
        rbObs.push({ out: q.out, cost: q.cost });
        if (step.tags.length > 3) {
          assert.equal((await proposeCostPolicy(v, COMPLETE_PAD12_COST_NI)).stage, "committed");
        }
      }

      return { p2CostObs, p3Obs, p3Modules, rbObs };
    } finally {
      await v.shutdown();
    }
  };

  const pub = await runScenario([multiPub, multiPub]);
  const sec = await runScenario([multiSec4, multiPub]);

  // Under P2_CostNI: values match, costs diverge (8 vs 12)
  assert.deepEqual(pub.p2CostObs.map(x => x.out), [[10, 25], [10, 25]]);
  assert.deepEqual(sec.p2CostObs.map(x => x.out), [[10, 25], [10, 25]]);
  assert.deepEqual(pub.p2CostObs.map(x => x.cost), [8, 8]);
  assert.deepEqual(sec.p2CostObs.map(x => x.cost), [8, 12]);

  // Under P3_FixedCost8: distinct TS modules executed, yet (out, cost) is identical!
  assert.deepEqual(pub.p3Modules, ["cost-pad8-rec-p3", "cost-pad8-rec-p3", "cost-pad8-rec-p3"]);
  assert.deepEqual(sec.p3Modules, ["cost-pad8-rec-p3", "cost-pad8-accum-p3", "cost-pad8-accum-p3"]);
  assert.deepEqual(pub.p3Obs, [{ out: [10, 25], cost: 8 }, { out: [10, 25], cost: 8 }]);
  assert.deepEqual(sec.p3Obs, [{ out: [10, 25], cost: 8 }, { out: [10, 25], cost: 8 }]);

  // After host rollback back to P2_CostNI: cost evolution channel re-opens (8 vs 12)
  assert.deepEqual(pub.rbObs.map(x => x.cost), [8, 8]);
  assert.deepEqual(sec.rbObs.map(x => x.cost), [8, 12]);
});
