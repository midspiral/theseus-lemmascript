import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { Vessel } from "../src/vessel.ts";
import { resolveDafnyBin } from "../examples/noninterference/gate.ts";
import {
  buildReflectiveBlueprint,
  createReflectivePreBootGate,
  createReflectiveShadowGate,
  getActivePolicyIndex,
  runTraceOnVessel,
} from "../examples/noninterference/reflective.ts";
import {
  TRIGGER_LEAK_SECRET_FREEZE,
  TRIGGER_LEAK_TOTAL_LEN,
  TRIGGER_PUBLIC_STARVATION,
  TRIGGER_STATIC_NONE,
} from "../examples/noninterference/triggers.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const COMPOSITION_DFY = resolve(__dirname, "../examples/noninterference/reflective_composition.dfy");

test("Dafny Reflective Non-Interference Composition Theorem + Non-Redundancy Counterexamples (0 errors, axiom-free)", () => {
  const src = readFileSync(COMPOSITION_DFY, "utf8");
  for (const line of src.split("\n")) {
    const code = line.replace(/\/\/.*$/, "");
    assert.equal(/\b(assume|axiom)\b/.test(code), false, `Forbidden assume/axiom in ${line}`);
  }
  const args = ["verify", "--verify-included-files", "--verification-time-limit", "20"];
  if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
  args.push(COMPOSITION_DFY);
  const res = spawnSync(resolveDafnyBin(), args, { encoding: "utf8", timeout: 60_000 });
  const out = `${res.stdout ?? ""}\n${res.stderr ?? ""}`.trim();
  assert.equal(res.status, 0, `Dafny failed:\n${out}`);
  assert.match(out, /\b0 errors\b/, `Expected 0 errors:\n${out}`);
});

test("Reflective Non-Interference on live Workers: evolution side-channel leaks, dual-protocol gating, and secret-gate counterexample", async () => {
  const sPub = { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5 };
  const sSec4 = {
    tags: [2, 2, 2, 1],
    secrets: [true, true, true, false],
    values: [99, 98, 97, 10],
    queryTag: 1,
    minValue: 5,
  };
  const sSecSameTag = {
    tags: [1, 1],
    secrets: [true, false],
    values: [999, 10],
    queryTag: 1,
    minValue: 5,
  };

  // 1. Live Evolution Side-Channel Leak A (`tags.length > 3`):
  //    Every query generation passes Dafny NI, yet low-equivalent traces diverge: [[], []] vs [[], [10]]!
  {
    const run = async (trace: typeof sPub[]) => {
      const v = new Vessel(buildReflectiveBlueprint(TRIGGER_LEAK_TOTAL_LEN), {
        preBootGate: createReflectivePreBootGate({ gateTrigger: false }),
        shadowGate: createReflectiveShadowGate(),
      });
      await v.boot();
      try {
        return await runTraceOnVessel(v, trace);
      } finally {
        await v.shutdown();
      }
    };
    const obsPub = await run([sPub, sPub]);
    const obsSec = await run([sSec4, sPub]);
    assert.deepEqual(obsPub.map(x => x.out), [[], []]);
    assert.deepEqual(obsSec.map(x => x.out), [[], [10]]);
    assert.deepEqual(obsPub.map(x => x.policyIndex), [0, 0]);
    assert.deepEqual(obsSec.map(x => x.policyIndex), [0, 2]);
  }

  // 2. Live Evolution Side-Channel Leak B (secret-dependent reflection freeze):
  //    Every query generation passes Dafny NI, yet low-equivalent traces diverge: [[], [10]] vs [[], []]!
  {
    const run = async (trace: typeof sPub[]) => {
      const v = new Vessel(buildReflectiveBlueprint(TRIGGER_LEAK_SECRET_FREEZE), {
        preBootGate: createReflectivePreBootGate({ gateTrigger: false }),
        shadowGate: createReflectiveShadowGate(),
      });
      await v.boot();
      try {
        return await runTraceOnVessel(v, trace);
      } finally {
        await v.shutdown();
      }
    };
    const obsPub = await run([sPub, sPub]);
    const obsSec = await run([sSecSameTag, sPub]);
    assert.deepEqual(obsPub.map(x => x.out), [[], [10]]);
    assert.deepEqual(obsSec.map(x => x.out), [[], []]);
  }

  // 3. Dual-protocol preBootGate (`gateTrigger: true`):
  //    Blocks BOTH leaking triggers before any Worker boots, admits verified NI trigger,
  //    and autonomously ratchets P0 -> P1 -> P2 identically across low-equivalent traces!
  {
    const multiPub = { tags: [1, 1], secrets: [false, false], values: [10, 25], queryTag: 1, minValue: 5 };
    const multiSec = {
      tags: [9, 1, 1, 1, 8, 1],
      secrets: [true, false, true, true, true, false],
      values: [500, 10, 999, 888, 777, 25],
      queryTag: 1,
      minValue: 5,
    };

    const runVerified = async (trace: typeof sPub[], testRejections: boolean) => {
      const v = new Vessel(buildReflectiveBlueprint(TRIGGER_STATIC_NONE), {
        preBootGate: createReflectivePreBootGate({ gateTrigger: true }),
        shadowGate: createReflectiveShadowGate(),
      });
      await v.boot();
      try {
        if (testRejections) {
          for (const bad of [TRIGGER_LEAK_TOTAL_LEN, TRIGGER_LEAK_SECRET_FREEZE]) {
            const res = await v.runStep<{ stage: string; genId?: number }>(
              1, { moduleId: "agent", exportName: "proposeTrigger" }, bad,
            ).promise;
            assert.equal(res.ok, true);
            if (res.ok) {
              assert.equal(res.value.stage, "rejected_preboot");
              assert.equal(v.getGen(res.value.genId!)?.preBootPassed, false);
            }
          }
        }
        const ok = await v.runStep<{ stage: string }>(
          1, { moduleId: "agent", exportName: "proposeTrigger" }, TRIGGER_PUBLIC_STARVATION,
        ).promise;
        assert.equal(ok.ok && ok.value.stage, "committed");
        const obs = await runTraceOnVessel(v, trace);
        return { obs, terminalPolicyIndex: getActivePolicyIndex(v) };
      } finally {
        await v.shutdown();
      }
    };

    const resPub = await runVerified([sPub, multiPub, multiPub], true);
    const resSec = await runVerified([sSec4, multiSec, multiSec], false);

    assert.deepEqual(resPub.obs.map(x => x.out), [[], [10], [10, 25]]);
    assert.deepEqual(resSec.obs.map(x => x.out), [[], [10], [10, 25]]);
    assert.deepEqual([...resPub.obs.map(x => x.policyIndex), resPub.terminalPolicyIndex], [0, 1, 2, 2]);
    assert.deepEqual([...resSec.obs.map(x => x.policyIndex), resSec.terminalPolicyIndex], [0, 1, 2, 2]);
    assert.deepEqual(resPub.obs.map(x => x.specName), resSec.obs.map(x => x.specName));
  }

  // 4. Live Secret-Peeking Admission Gate Counterexample (Theorem 3):
  //    BOTH query policies AND reflection trigger are Dafny-verified NI, yet a
  //    secret-dependent shadowGate STILL breaks trace-level Non-Interference!
  {
    const runWithSecretGate = async (trace: typeof sPub[]) => {
      let currentStoreHasSecret = false;
      const baseShadow = createReflectiveShadowGate();
      const v = new Vessel(buildReflectiveBlueprint(TRIGGER_PUBLIC_STARVATION), {
        preBootGate: createReflectivePreBootGate({ gateTrigger: true }),
        shadowGate: async (vessel, candGenId, signal) => {
          if (currentStoreHasSecret) return { ok: false, error: "secret-dependent lockdown" };
          return baseShadow(vessel, candGenId, signal);
        },
      });
      await v.boot();
      try {
        const obs = [];
        for (const input of trace) {
          currentStoreHasSecret = input.secrets.some(Boolean);
          const r = await v.runStep<{ out: number[]; policyIndex: number }>(
            1, { moduleId: "agent", exportName: "step" }, input,
          ).promise;
          assert.equal(r.ok, true);
          if (r.ok) obs.push(r.value);
        }
        return obs;
      } finally {
        await v.shutdown();
      }
    };

    const obsPub = await runWithSecretGate([sPub, sPub]);
    const obsSec = await runWithSecretGate([sSecSameTag, sPub]);
    assert.deepEqual(obsPub.map(x => x.out), [[], [10]]);
    assert.deepEqual(obsSec.map(x => x.out), [[], []]);
  }
});
