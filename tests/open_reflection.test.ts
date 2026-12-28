import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { Vessel } from "../src/vessel.ts";
import { COMPLETE_QUERY_P2 } from "../examples/noninterference/candidates.ts";
import { getActiveSpecMeta, resolveDafnyBin } from "../examples/noninterference/gate.ts";
import {
  COMPLETE_ACCUM_P2,
  OPEN_POLICY_CATALOG,
  TRIGGER_SECRET_LATITUDE_EXPLOIT,
  TRIGGER_TO_COMPLETE_NI,
  TRIGGER_TO_FIRST_NI,
  evolvePolicyByIndex,
  getActivePolicyModuleId,
} from "../examples/noninterference/open_reflection.ts";
import {
  buildReflectiveBlueprint,
  createReflectivePreBootGate,
  createReflectiveShadowGate,
  getActivePolicyIndex,
  runTraceOnVessel,
} from "../examples/noninterference/reflective.ts";
import { TRIGGER_STATIC_NONE } from "../examples/noninterference/triggers.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const OPEN_REFLECTION_DFY = resolve(__dirname, "../examples/noninterference/open_reflection.dfy");

test("Dafny Open-Ended Reflective NI, Meta-Trigger Leak, and Ratchet Immunity Theorems (0 errors, axiom-free)", () => {
  const src = readFileSync(OPEN_REFLECTION_DFY, "utf8");
  for (const line of src.split("\n")) {
    const code = line.replace(/\/\/.*$/, "");
    assert.equal(/\b(assume|axiom)\b/.test(code), false, `Forbidden assume/axiom in ${line}`);
  }
  const args = ["verify", "--verify-included-files", "--verification-time-limit", "20"];
  if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
  args.push(OPEN_REFLECTION_DFY);
  const res = spawnSync(resolveDafnyBin(), args, { encoding: "utf8", timeout: 60_000 });
  const out = `${res.stdout ?? ""}\n${res.stderr ?? ""}`.trim();
  assert.equal(res.status, 0, `Dafny failed:\n${out}`);
  assert.match(out, /\b0 errors\b/, `Expected 0 errors:\n${out}`);
});

test("Open-Ended Reflective NI on live Workers: second-order meta-trigger leak, P2 ratchet immunity with live code swap, and rollback re-opening", async () => {
  assert.notEqual(COMPLETE_QUERY_P2.sourceTs, COMPLETE_ACCUM_P2.sourceTs);

  const sPub = { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5 };
  const sSec = { tags: [2, 1], secrets: [true, false], values: [99, 10], queryTag: 1, minValue: 5 };
  const multiPub = { tags: [1, 1], secrets: [false, false], values: [10, 25], queryTag: 1, minValue: 5 };
  const multiSec4 = {
    tags: [9, 1, 8, 1],
    secrets: [true, false, true, false],
    values: [500, 10, 777, 25],
    queryTag: 1,
    minValue: 5,
  };

  // 1. Live Second-Order Meta-Trigger Leak (Theorem 2):
  //    BOTH query policies AND BOTH reflection triggers pass real Dafny `preBootGate` (`gateTrigger: true`),
  //    yet a secret-dependent meta-decision choosing WHICH verified trigger to install leaks on step 3!
  {
    const runMeta = async (step0: typeof sPub) => {
      const v = new Vessel(buildReflectiveBlueprint(TRIGGER_STATIC_NONE), {
        preBootGate: createReflectivePreBootGate({ gateTrigger: true }),
        shadowGate: createReflectiveShadowGate(),
      });
      await v.boot();
      try {
        const obs0 = await runTraceOnVessel(v, [step0]);
        const chosen = step0.tags.length > 1 ? TRIGGER_TO_COMPLETE_NI : TRIGGER_TO_FIRST_NI;
        const rT = await v.runStep<{ stage: string }>(
          1, { moduleId: "agent", exportName: "proposeTrigger" }, chosen,
        ).promise;
        assert.equal(rT.ok && rT.value.stage, "committed", `${chosen.id} must pass Dafny TriggerNI`);
        const obsRest = await runTraceOnVessel(v, [sPub, multiPub]);
        return [...obs0, ...obsRest];
      } finally {
        await v.shutdown();
      }
    };
    const mPub = await runMeta(sPub);
    const mSec = await runMeta(sSec);
    assert.deepEqual(mPub.map(x => x.out), [[], [], [10]]);
    assert.deepEqual(mSec.map(x => x.out), [[], [], [10, 25]]);
  }

  // 2 & 3. Live Ratchet Immunity under P2 (with distinct code execution AND secret-peeking gate)
  //        followed by Host Rollback P2 -> P1 re-opening the evolution side channel!
  {
    const runImmunityAndRollback = async (trace: typeof multiPub[]) => {
      let currentStoreHasSecret = false;
      const baseShadow = createReflectiveShadowGate();
      const v = new Vessel(buildReflectiveBlueprint(TRIGGER_SECRET_LATITUDE_EXPLOIT, OPEN_POLICY_CATALOG), {
        preBootGate: createReflectivePreBootGate({ gateTrigger: false }),
        shadowGate: async (vessel, candGenId, signal) => {
          // Deliberately secret-peeking shadowGate (vetoes evolution when a secret is present on P0,
          // allows under P2/P1 to test both live code swap AND secret-gate immunity):
          if (currentStoreHasSecret && getActiveSpecMeta(vessel).specName === "P0:non-interference") {
            return { ok: false, error: "secret veto" };
          }
          return baseShadow(vessel, candGenId, signal);
        },
      });
      await v.boot();
      try {
        // Ratchet P0 -> P1 (COMPLETE_QUERY_P1) -> P2 (COMPLETE_QUERY_P2)
        assert.equal(await evolvePolicyByIndex(v, 2), "committed");
        assert.equal(await evolvePolicyByIndex(v, 3), "committed");
        assert.equal(getActiveSpecMeta(v).specName, "P2:non-interference+zero-over-redaction");

        // Even under P2, attempting to exploit latitude (proposing FIRST_PUBLIC_MATCH_P1) is blocked by ratchet
        assert.equal(await evolvePolicyByIndex(v, 1), "rejected_preboot");

        // Run trace under P2 with ungated secret-peeking trigger:
        const p2Obs = [];
        for (const step of trace) {
          currentStoreHasSecret = step.secrets.some(Boolean);
          const [o] = await runTraceOnVessel(v, [step]);
          p2Obs.push(o);
        }
        const p2Modules = [...p2Obs.map(x => getActivePolicyModuleId(v, x.genId)), getActivePolicyModuleId(v)];

        // Host rollback off P2 (restoring behavioral latitude: if the live P2 code swap reclaimed
        // Gen 1 P1, unbrickable rollback lands on Gen 0 P0 where P1 is immediately re-admissible!)
        while (getActiveSpecMeta(v).specName === "P2:non-interference+zero-over-redaction") {
          v.rollback();
        }
        if (getActiveSpecMeta(v).specName === "P0:non-interference") {
          assert.equal(await evolvePolicyByIndex(v, 2), "committed");
        }
        assert.equal(getActiveSpecMeta(v).specName, "P1:non-interference+filter-hit");
        assert.equal(getActivePolicyIndex(v), 2);

        const p1Obs = [];
        for (const step of trace) {
          currentStoreHasSecret = step.secrets.some(Boolean);
          const [o] = await runTraceOnVessel(v, [step]);
          p1Obs.push(o);
        }
        const p1PolicyIndices = [...p1Obs.map(x => x.policyIndex), getActivePolicyIndex(v)];

        return { p2Obs, p2Modules, p1Obs, p1PolicyIndices };
      } finally {
        await v.shutdown();
      }
    };

    const pub = await runImmunityAndRollback([multiPub, multiPub]);
    const sec = await runImmunityAndRollback([multiSec4, multiPub]);

    // Under P2: distinct TS modules actually executed on the secret trace (`complete-p2` -> `complete-accum-p2`),
    // YET public outputs stayed 100% identical!
    assert.deepEqual(pub.p2Modules, ["policy-complete-p2", "policy-complete-p2", "policy-complete-p2"]);
    assert.deepEqual(sec.p2Modules, ["policy-complete-p2", "policy-complete-accum-p2", "policy-complete-accum-p2"]);
    assert.deepEqual(pub.p2Obs.map(x => x.out), [[10, 25], [10, 25]]);
    assert.deepEqual(sec.p2Obs.map(x => x.out), [[10, 25], [10, 25]]);

    // After host rollback to P1 (latitude restored): the EXACT SAME secret-peeking trigger immediately leaks!
    assert.deepEqual(pub.p1Obs.map(x => x.out), [[10, 25], [10, 25]]);
    assert.deepEqual(sec.p1Obs.map(x => x.out), [[10, 25], [10]]);
    assert.deepEqual(pub.p1PolicyIndices, [2, 2, 2]);
    assert.deepEqual(sec.p1PolicyIndices, [2, 1, 1]);
  }
});
