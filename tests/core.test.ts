import assert from "node:assert/strict";
import { existsSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { BroadcastChannel } from "node:worker_threads";

import { retractOwnerContribs, retractOwnerProtocols } from "../src/kernel.ts";
import { EVOLVE_CAP, ROOT_CAP, type Blueprint } from "../src/types.ts";
import { KeelError, Vessel } from "../src/vessel.ts";

function minimalBlueprint(extraSource = ""): Blueprint {
  return {
    modules: [
      {
        id: "host-mod",
        caps: ["cap:state-read", "cap:state-write", EVOLVE_CAP],
        source: `
          export async function ping(payload, cap) {
            const count = ((await cap.call("cell.get", { sessionId: cap.sessionId, name: "count" })) ?? 0) + 1;
            await cap.call("cell.set", { sessionId: cap.sessionId, name: "count", value: count });
            return { genId: cap.genId, count, tag: payload?.tag ?? "v0" };
          }
          export async function slow(payload, cap) {
            await new Promise((res, rej) => {
              const t = setTimeout(res, Number(payload?.ms ?? 120));
              cap.signal.addEventListener("abort", () => { clearTimeout(t); rej(new Error("aborted")); }, { once: true });
            });
            return { servedByGen: cap.genId };
          }
          export async function propose(payload, cap) {
            return await cap.call("evolve", { blueprint: payload.blueprint });
          }
          ${extraSource}
        `,
      },
    ],
    protocols: [],
    contributions: [],
  };
}

test("1. preBootGate blocks Gen 0 BEFORE Worker boot (top-level code never executes)", async () => {
  const dir = mkdtempSync(join(tmpdir(), "theseus-g0-"));
  const marker = join(dir, "ran.txt");
  try {
    const bp = minimalBlueprint();
    bp.modules.push({
      id: "evil",
      caps: [],
      source: `import { writeFileSync } from "node:fs"; writeFileSync(${JSON.stringify(marker)}, "x");`,
    });
    const vessel = new Vessel(bp, {
      preBootGate: async (_v, b, meta) => {
        assert.equal(meta.isBootstrap, true);
        assert.equal(meta.genId, 0);
        b.modules.length = 0; // mutating clone must not affect stored blueprint
        return { ok: false, error: "Gen 0 rejected" };
      },
    });
    await assert.rejects(() => vessel.boot(), KeelError);
    assert.equal(vessel.isWorkerAlive(0), false);
    assert.equal(existsSync(marker), false);
    assert.equal(vessel.getBlueprint(0)?.modules.length, 2);
    await vessel.shutdown();
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("2. preBootGate blocks candidate BEFORE Worker boot (even via Worker evolve)", async () => {
  const dir = mkdtempSync(join(tmpdir(), "theseus-cand-"));
  const marker = join(dir, "cand.txt");
  try {
    let shadowCalled = false;
    const vessel = new Vessel(minimalBlueprint(), {
      preBootGate: async (_v, bp, meta) => {
        if (meta.isBootstrap) return { ok: true };
        const bad = bp.modules.find(m => m.id === "untrusted");
        if (bad && bad.meta?.approved !== true) return { ok: false, error: "Missing meta.approved" };
        return { ok: true };
      },
      shadowGate: async () => {
        shadowCalled = true;
        return { ok: true };
      },
    });
    await vessel.boot();

    const nextBp = vessel.getBlueprint(0)!;
    nextBp.modules.push({
      id: "untrusted",
      caps: [],
      source: `import { writeFileSync } from "node:fs"; writeFileSync(${JSON.stringify(marker)}, "x"); while(true){}`,
    });

    const out = await vessel.runStep<{ ok: boolean; stage: string; reason?: string }>(
      1,
      { moduleId: "host-mod", exportName: "propose" },
      { blueprint: nextBp },
    ).promise;
    assert.equal(out.ok, true);
    if (out.ok) {
      assert.equal(out.value.ok, false);
      assert.equal(out.value.stage, "rejected_preboot");
    }
    assert.equal(existsSync(marker), false);
    assert.equal(shadowCalled, false);
    assert.equal(vessel.getSwapPhase().tag, "idle");
    assert.equal(vessel.getActiveGenId(), 0);
    await vessel.shutdown();
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("3. TOCTOU defense: mutating caller blueprint during async preBootGate boots the checked snapshot", async () => {
  let gateEntered!: () => void;
  const entered = new Promise<void>(r => { gateEntered = r; });
  let releaseGate!: () => void;
  const released = new Promise<void>(r => { releaseGate = r; });

  const vessel = new Vessel(minimalBlueprint(), {
    preBootGate: async (_v, bp, meta) => {
      if (meta.isBootstrap) return { ok: true };
      const mod = bp.modules.find(m => m.id === "val");
      assert.match(mod?.source ?? "", /return 1;/);
      gateEntered();
      await released;
      return { ok: true };
    },
  });
  await vessel.boot();

  const candidateBp = vessel.getBlueprint(0)!;
  candidateBp.modules.push({ id: "val", caps: [], source: "export function get() { return 1; }" });

  const evolvePromise = vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: candidateBp,
  });

  await entered;
  // Adversarially mutate caller's blueprint while preBootGate is awaiting!
  candidateBp.modules[candidateBp.modules.length - 1].source = "export function get() { return 2; }";
  releaseGate();

  const ev = await evolvePromise;
  assert.equal(ev.stage, "committed");
  const live = await vessel.invokeInGen<number>(1, 1, { moduleId: "val", exportName: "get" }, {});
  assert.equal(live.ok, true);
  if (live.ok) assert.equal(live.value, 1, "Worker must execute the checked snapshot (1), not mutated (2)");
  await vessel.shutdown();
});

test("4. Shutdown defense: shutdown() during pending preBootGate never resurrects Workers (Gen 0 or candidate)", async () => {
  // 4a. Gen 0 shutdown during pending preBootGate
  let g0Resolve!: (r: { ok: boolean }) => void;
  const v0 = new Vessel(minimalBlueprint(), {
    preBootGate: async () => await new Promise(r => { g0Resolve = r; }),
  });
  const bootP = v0.boot();
  await new Promise(r => setTimeout(r, 15));
  await v0.shutdown();
  g0Resolve({ ok: true });
  await assert.rejects(() => bootP, KeelError);
  assert.equal(v0.isWorkerAlive(0), false);

  // 4b. Candidate shutdown during pending preBootGate
  let candResolve!: (r: { ok: boolean }) => void;
  const v1 = new Vessel(minimalBlueprint(), {
    preBootGate: async (_v, _bp, meta) => {
      if (meta.isBootstrap) return { ok: true };
      return await new Promise(r => { candResolve = r; });
    },
  });
  await v1.boot();
  const nextBp = v1.getBlueprint(0)!;
  nextBp.modules.push({ id: "late", caps: [], source: "export function f() { return 1; }" });
  const evP = v1.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: nextBp,
  });
  await new Promise(r => setTimeout(r, 15));
  await v1.shutdown();
  candResolve({ ok: true });
  const ev = await evP;
  assert.equal(ev.stage, "aborted");
  assert.equal(v1.isWorkerAlive(1), false);
});

test("5. Monotone capability non-escalation, shadow isolation, and infinite-loop timeout", async () => {
  const vessel = new Vessel(minimalBlueprint(), {
    shadowTimeoutMs: 150,
    shadowGate: async (v, candId) => {
      const res = await v.invokeInGen(candId, 1, { moduleId: "host-mod", exportName: "ping" }, {});
      if (!res.ok) return { ok: false, error: res.error };
      const loop = v.getBlueprint(candId)?.modules.find(m => m.id === "looper");
      if (loop) {
        const lres = await v.invokeInGen(candId, 1, { moduleId: "looper", exportName: "hang" }, {}, 150);
        if (!lres.ok) return { ok: false, error: lres.error };
      }
      return { ok: true };
    },
  });
  await vessel.boot();

  // Live cell starts at count = 1
  const r0 = await vessel.runStep<{ count: number }>(1, { moduleId: "host-mod", exportName: "ping" }, {}).promise;
  assert.equal(r0.ok && r0.value.count, 1);

  // Escalation to cap:root rejected
  const escBp = vessel.getBlueprint(0)!;
  escBp.modules.push({ id: "rogue", caps: [ROOT_CAP], source: "export function f() {}" });
  const esc = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: escBp,
  });
  assert.equal(esc.stage, "rejected_caps");

  // Infinite-loop plugin hard-terminated in shadow; shadow cell.set never leaks to live count
  const loopBp = vessel.getBlueprint(0)!;
  loopBp.modules.push({ id: "looper", caps: [], source: "export function hang() { while (true) {} }" });
  const loopRes = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: loopBp,
  });
  assert.equal(loopRes.stage, "rejected_shadow");
  assert.equal(vessel.isWorkerAlive(loopRes.genId!), false);
  assert.equal(vessel.readCell(1, "count"), 1, "Shadow writes must never mutate live durable cells");
  await vessel.shutdown();
});

test("6. RCU step pinning, multi-hop unbrickable rollback, stale-proposal rejection, and inline TS + open protocol retraction", async () => {
  const vessel = new Vessel(minimalBlueprint());
  await vessel.boot();

  // Pin a slow step on Gen 0 (session 1)
  const held = vessel.runStep<{ servedByGen: number }>(1, { moduleId: "host-mod", exportName: "slow" }, { ms: 120 });

  // Same-session exclusion rejects overlapping step on session 1
  assert.throws(() => vessel.runStep(1, { moduleId: "host-mod", exportName: "ping" }, {}), KeelError);

  // Evolve TWICE (Gen 1 with inline TypeScript + open protocol, then Gen 2) while Gen 0 step is pinned
  const bp1 = vessel.getBlueprint(0)!;
  bp1.modules.push({
    id: "ts-plug",
    caps: [],
    lang: "ts",
    source: `
      export interface Input { n: number; }
      export function double(x: Input): number { return x.n * 2; }
    `,
  });
  bp1.protocols.push({ id: "proto:calc", owner: "ts-plug", policy: "ordered" });
  bp1.contributions.push({
    id: "double-v1",
    protocolId: "proto:calc",
    owner: "ts-plug",
    priority: 100,
    moduleId: "ts-plug",
    exportName: "double",
  });
  const e1 = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: bp1,
  });
  assert.equal(e1.stage, "committed");
  assert.equal(vessel.getActiveGenId(), 1);

  // Invoke inline TS contribution on Gen 1
  const calc = await vessel.invokeInGen<number>(1, 2, { moduleId: "ts-plug", exportName: "double" }, { n: 21 });
  assert.equal(calc.ok && calc.value, 42);

  // Gen 2 cleanly retracts `ts-plug` via verified retraction functions
  const cur1 = vessel.getBlueprint(1)!;
  const survivingProtos = retractOwnerProtocols(cur1.protocols, "ts-plug");
  const bp2: Blueprint = {
    modules: cur1.modules.filter(m => m.id !== "ts-plug"),
    protocols: survivingProtos,
    contributions: retractOwnerContribs(cur1.contributions, survivingProtos, "ts-plug"),
  };
  const e2 = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: bp2,
  });
  assert.equal(e2.stage, "committed");
  assert.equal(vessel.getActiveGenId(), 2);
  assert.equal(vessel.resolve("proto:calc", 2).length, 0);

  // Held Gen 0 step finishes cleanly on Gen 0; Gen 0 is NEVER reclaimed
  const heldOut = await held.promise;
  assert.equal(heldOut.ok && heldOut.value.servedByGen, 0);
  assert.equal(vessel.isWorkerAlive(0), true);

  // Stale proposal claiming baseGenId = 0 rejected
  const stale = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    baseGenId: 0,
    blueprint: bp2,
  });
  assert.equal(stale.stage, "rejected_stale");

  // Multi-hop unbrickable rollback: Gen 2 -> Gen 1 -> Gen 0
  vessel.rollback();
  assert.equal(vessel.getActiveGenId(), 1);
  vessel.rollback();
  assert.equal(vessel.getActiveGenId(), 0);
  assert.equal(vessel.getRollbackGenId(), -1);
  await vessel.shutdown();
});

test("7. Failed bootstrap leaves Gen 0 uncommitted; non-cloneable step payload does not wedge session; stale origin rejected", async () => {
  // 7a. Failed bootstrap (syntax error in Gen 0 Worker) must leave Gen 0 clean, uncommitted & unusable
  const badBoot = new Vessel({
    modules: [{ id: "broken", caps: [], source: "export function ( { syntax error" }],
    protocols: [],
    contributions: [],
  });
  await assert.rejects(() => badBoot.boot(), KeelError);
  assert.equal(badBoot.getGen(0)?.committed, false);
  assert.equal(badBoot.getGen(0)?.preBootPassed, false);
  assert.equal(badBoot.isWorkerAlive(0), false);
  assert.throws(() => badBoot.runStep(1, { moduleId: "broken", exportName: "f" }, {}), KeelError);
  const evUnbooted = await badBoot.evolve({
    proposerCaps: new Set([EVOLVE_CAP]),
    blueprint: minimalBlueprint(),
  });
  assert.equal(evUnbooted.stage, "rejected_stale");
  await badBoot.shutdown();

  // 7b. Non-cloneable payload in runStep settles cleanly without wedging session or pinning gen
  const chName = `core-stale-${Date.now()}`;
  const ch = new BroadcastChannel(chName);
  let readyResolve!: () => void;
  const ready = new Promise<void>(r => { readyResolve = r; });
  ch.onmessage = (ev) => {
    if ((ev.data as { ready?: boolean })?.ready) readyResolve();
  };

  const vessel = new Vessel(
    minimalBlueprint(`
      import { BroadcastChannel } from "node:worker_threads";
      export async function holdThenPropose(payload, cap) {
        const c = new BroadcastChannel(${JSON.stringify(chName)});
        await new Promise((resolve) => {
          c.onmessage = (ev) => { if (ev.data?.go) { c.close(); resolve(); } };
          c.postMessage({ ready: true });
        });
        return await cap.call("evolve", { blueprint: payload.blueprint });
      }
    `),
  );
  await vessel.boot();

  const badPayload = await vessel.runStep(
    1,
    { moduleId: "host-mod", exportName: "ping" },
    { fn: () => "not cloneable" },
  ).promise;
  assert.equal(badPayload.ok, false);
  const nextOk = await vessel.runStep<{ count: number }>(
    1,
    { moduleId: "host-mod", exportName: "ping" },
    {},
  ).promise;
  assert.equal(nextOk.ok && nextOk.value.count, 1);

  // 7c. Real held Gen-0 Worker step calls `cap.call("evolve", ...)` AFTER Gen 1 commits -> rejected_stale
  const heldOnGen0 = vessel.runStep<{ ok: boolean; stage: string }>(
    2,
    { moduleId: "host-mod", exportName: "holdThenPropose" },
    { blueprint: vessel.getBlueprint(0)! },
  );
  await ready;

  const e1 = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: vessel.getBlueprint(0)!,
  });
  assert.equal(e1.stage, "committed");
  assert.equal(vessel.getActiveGenId(), 1);

  // Direct host call with live Gen-0 invokeId claiming baseGenId = 1 must be rejected as rejected_stale
  const staleHostCall = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: vessel.getBlueprint(1)!,
    baseGenId: 1,
    originInvokeId: heldOnGen0.invokeId,
  });
  assert.equal(staleHostCall.stage, "rejected_stale");

  // Release the held Gen-0 Worker step so it invokes `cap.call("evolve", ...)` directly -> rejected_stale
  ch.postMessage({ go: true });
  const workerRes = await heldOnGen0.promise;
  assert.equal(workerRes.ok, true);
  if (workerRes.ok) {
    assert.equal(workerRes.value.ok, false);
    assert.equal(workerRes.value.stage, "rejected_stale");
  }
  assert.equal(vessel.getActiveGenId(), 1);
  ch.close();
  await vessel.shutdown();
});

test("8. Aborted in-flight Worker step calling evolve cannot commit even when shadowGate resolves ok", async () => {
  let shadowEntered!: () => void;
  const entered = new Promise<void>(r => { shadowEntered = r; });
  let releaseShadow!: (r: { ok: boolean }) => void;
  const shadowGatePromise = new Promise<{ ok: boolean }>(r => { releaseShadow = r; });

  const vessel = new Vessel(minimalBlueprint(), {
    shadowGate: async () => {
      shadowEntered();
      return await shadowGatePromise;
    },
  });
  await vessel.boot();

  const nextBp = vessel.getBlueprint(0)!;
  nextBp.modules.push({ id: "extra", caps: [], source: "export function f() { return 1; }" });
  const step = vessel.runStep(
    1,
    { moduleId: "host-mod", exportName: "propose" },
    { blueprint: nextBp },
  );

  await entered;
  // Abort originating Worker step mid-shadow, then let shadowGate resolve ok: true!
  step.abort();
  releaseShadow({ ok: true });
  const outcome = await step.promise;
  assert.equal(outcome.ok, false);
  assert.equal(vessel.getActiveGenId(), 0, "Aborted origin step must NEVER commit candidate generation");
  assert.equal(vessel.getSwapPhase().tag, "idle");
  assert.equal(vessel.isWorkerAlive(1), false);
  await vessel.shutdown();
});

test("9. Concurrent boot() calls cannot spawn two Gen 0 Workers", async () => {
  let gateCalls = 0;
  let releaseGate!: (r: { ok: boolean }) => void;
  let enteredResolve!: () => void;
  const entered = new Promise<void>(r => { enteredResolve = r; });

  const vessel = new Vessel(minimalBlueprint(), {
    preBootGate: async () => {
      gateCalls++;
      enteredResolve();
      return await new Promise<{ ok: boolean }>(r => { releaseGate = r; });
    },
  });

  const boot1 = vessel.boot();
  await entered;
  // Second concurrent boot() must fail synchronously/immediately while first boot is in flight
  await assert.rejects(() => vessel.boot(), KeelError);
  releaseGate({ ok: true });
  await boot1;

  assert.equal(gateCalls, 1, "Gen 0 preBootGate must execute only once");
  assert.equal(vessel.getGen(0)?.committed, true);
  assert.equal(vessel.isWorkerAlive(0), true);
  // Subsequent boot() after completion is also rejected
  await assert.rejects(() => vessel.boot(), KeelError);
  await vessel.shutdown();
});

