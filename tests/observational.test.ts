import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { Vessel } from "../src/vessel.ts";
import { resolveDafnyBin } from "../examples/noninterference/gate.ts";
import {
  COMPLETE_PAD8_ACCUM_P3,
  COMPLETE_PAD8_COST_NI,
  COMPLETE_PAD8_P3,
  COMPLETE_UNPADDED_P2_COST,
  COMPLETE_UNPADDED_P2_VALUE,
  SPEC_P2_COST_NI,
  buildCostBlueprint,
  createCostPreBootGate,
  createCostShadowGate,
  getActiveCostMeta,
  proposeCostPolicy,
  runCostStep,
  runObservationalScenario,
} from "../examples/observational/demo.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const OBS_REFLECTION_DFY = resolve(__dirname, "../examples/observational/observational_reflection.dfy");

test("Dafny Observational Reflection Theorems: unified ObsEq maximality, enrichment re-opens channel, P3 restores both (0 errors, axiom-free)", () => {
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

test("Observational Reflection on live Workers: runtime bounds, unpadded cost leak, P2_CostNI channel, P3_FixedCost8 immunity, and rollback", async () => {
  assert.equal(COMPLETE_PAD8_COST_NI.sourceTs, COMPLETE_PAD8_P3.sourceTs);
  assert.equal(COMPLETE_PAD8_COST_NI.proofDfy, COMPLETE_PAD8_P3.proofDfy);
  assert.notEqual(COMPLETE_PAD8_P3.sourceTs, COMPLETE_PAD8_ACCUM_P3.sourceTs);

  const sPub = { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5 };
  const sSec4 = { tags: [2, 2, 2, 1], secrets: [true, true, true, false], values: [99, 98, 97, 10], queryTag: 1, minValue: 5 };
  const multiPub = { tags: [1, 1], secrets: [false, false], values: [10, 25], queryTag: 1, minValue: 5 };
  const multiSec4 = { tags: [9, 1, 8, 1], secrets: [true, false, true, false], values: [500, 10, 777, 25], queryTag: 1, minValue: 5 };

  // 1 & 2. Unpadded P2_Value leaks cost; P2_CostNI rejects unpadded & downgrades; runtime enforces <= 8 and equal lengths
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

      assert.equal((await proposeCostPolicy(v, COMPLETE_PAD8_COST_NI)).stage, "committed");
      assert.equal(getActiveCostMeta(v).specName, SPEC_P2_COST_NI.specName);
      assert.equal((await proposeCostPolicy(v, COMPLETE_UNPADDED_P2_VALUE)).stage, "rejected_preboot");

      // Out-of-domain inputs (9 records or mismatched lengths) rejected by runtime guard
      await assert.rejects(
        runCostStep(v, {
          tags: [1, 1, 1, 1, 1, 1, 1, 1, 1],
          secrets: [false, false, false, false, false, false, false, false, false],
          values: [10, 10, 10, 10, 10, 10, 10, 10, 10],
          queryTag: 1,
          minValue: 5,
        }),
        /length <= 8/,
      );
      await assert.rejects(
        runCostStep(v, { tags: [1, 2], secrets: [false], values: [10, 20], queryTag: 1, minValue: 5 }),
        /equal-length arrays/,
      );
    } finally {
      await v.shutdown();
    }
  }

  // 3, 4 & 5. Shared paired scenario: P2_CostNI channel -> P3_FixedCost8 immunity + distinct swap -> rollback re-opening
  const pub = await runObservationalScenario([multiPub, multiPub]);
  const sec = await runObservationalScenario([multiSec4, multiPub]);

  assert.equal(pub.p3RejectedPad12, "rejected_preboot");
  assert.equal(pub.p3RejectedDowngrade, "rejected_preboot");

  assert.deepEqual(pub.p2CostObs.map(x => x.out), [[10, 25], [10, 25]]);
  assert.deepEqual(sec.p2CostObs.map(x => x.out), [[10, 25], [10, 25]]);
  assert.deepEqual(pub.p2CostObs.map(x => x.cost), [8, 8]);
  assert.deepEqual(sec.p2CostObs.map(x => x.cost), [8, 12]);

  assert.deepEqual(pub.p3Modules, ["cost-pad8-rec-p3", "cost-pad8-rec-p3", "cost-pad8-rec-p3"]);
  assert.deepEqual(sec.p3Modules, ["cost-pad8-rec-p3", "cost-pad8-accum-p3", "cost-pad8-accum-p3"]);
  assert.deepEqual(pub.p3Obs, [{ out: [10, 25], cost: 8 }, { out: [10, 25], cost: 8 }]);
  assert.deepEqual(sec.p3Obs, [{ out: [10, 25], cost: 8 }, { out: [10, 25], cost: 8 }]);

  assert.deepEqual(pub.rbObs.map(x => x.cost), [8, 8]);
  assert.deepEqual(sec.rbObs.map(x => x.cost), [8, 12]);

  // Regression: consecutive 4-record queries must not re-install pad12 and reclaim pad8 before rollback
  const secRepeat = await runObservationalScenario([multiSec4, multiSec4]);
  assert.deepEqual(secRepeat.p2CostObs.map(x => x.cost), [8, 12]);
  assert.deepEqual(secRepeat.p3Obs, [{ out: [10, 25], cost: 8 }, { out: [10, 25], cost: 8 }]);
  assert.deepEqual(secRepeat.rbObs.map(x => x.cost), [8, 12]);
});
