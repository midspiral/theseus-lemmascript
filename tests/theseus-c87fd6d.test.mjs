// Copy this file into tests/ and run node --test tests/theseus-c87fd6d.test.mjs
// from the Theseus root on Node 24. Uses real workers and no external services.
// The first case is a passing control. The other five expose issues in c87fd6d.
import test from "node:test";
import assert from "node:assert/strict";
import { Vessel } from "../src/runtime/vessel.ts";
import {
  BOOTSTRAP_AGENT_CAPS,
  buildTaggerEvolution,
  createBootstrapBlueprint,
} from "../src/plugins/blueprints.ts";

const target = { moduleId: "core-agent", exportName: "runTurn" };

async function boot(t, bp = createBootstrapBlueprint()) {
  const v = new Vessel(bp, {
    shadowTimeoutMs: 5000,
    shadowRunner: (host, gen) => host.invokeInGeneration(
      gen, 9, target, { sessionId: 9, userMessage: "probe" }, 5000,
    ),
  });
  t.after(() => v.shutdown());
  await v.boot();
  return v;
}

function turn(v, sessionId, userMessage) {
  return v.launchPinnedStep(sessionId, target, { sessionId, userMessage }).promise;
}

function propose(v, blueprint, shadowTest) {
  return v.proposeAndEvolve({
    proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS), blueprint, shadowTest,
  });
}

async function commit(v, bp = createBootstrapBlueprint(), shadowTest) {
  const result = await propose(v, bp, shadowTest);
  assert.equal(result.stage, "committed", result.reason);
  return result.genId;
}

// Control the lifetime of the pin explicitly, so worker startup speed is irrelevant.
for (const overlap of [false, true]) {
  test(overlap ? "rollback during reclamation keeps a live anchor"
               : "control: rollback after reclamation reaches G0", async t => {
    const v = await boot(t);
    assert.equal(await commit(v), 1);
    const pin = v.startStep(1);
    await commit(v);
    await commit(v);
    assert.equal(v.getActiveGenId(), 3);
    assert.equal(v.workers.isAlive(1), true);
    v.finishStep(pin.stepId);

    const draining = v.terminateGeneration(1);
    if (!overlap) await draining;
    v.rollbackGeneration();
    await draining;

    assert.equal(v.getActiveGenId(), 2);
    assert.equal(v.getRollbackGenId(), 0, "G1 is gone. G2 must fall back to G0.");
    v.rollbackGeneration();
    assert.equal(v.getActiveGenId(), 0);
    assert.equal(v.workers.isAlive(0), true);
  });
}

test("two successful turns in one session survive a generation change", async t => {
  const bp = createBootstrapBlueprint();
  // Hold the old turn after it reads the transcript, before it writes its reply.
  const llm = bp.modules.find(m => m.id === "mock-llm");
  delete llm.filePath;
  llm.source = `
    const arrived = Promise.withResolvers();
    const released = Promise.withResolvers();
    export function ready() { return arrived.promise; }
    export function release() { released.resolve(); }
    export async function decide() {
      arrived.resolve();
      await released.promise;
      return { kind: "reply", text: "first reply" };
    }
  `;
  const v = await boot(t, bp);
  const signal = name => v.invokeInGeneration(
    0, 1, { moduleId: "mock-llm", exportName: name }, {}, 5000,
  );
  const first = turn(v, 1, "first");
  assert.equal((await signal("ready")).ok, true);
  await commit(v);
  const second = turn(v, 1, "second");
  // Let the new worker make progress. A per-session queue can still complete
  // this unrelated turn even when session 1 is waiting on the old worker.
  assert.equal((await turn(v, 2, "unrelated")).ok, true);
  assert.equal((await signal("release")).ok, true);
  const results = await Promise.all([first, second]);
  const successes = ["first", "second"].filter((_, i) => results[i].ok);
  assert.ok(successes.length > 0);
  const users = v.log.readCell(1, "transcript").filter(m => m.role === "user");
  assert.deepEqual(users.map(m => m.content).sort(), successes);
});

test("a rejected shadow runner releases the candidate and permits rollback", async t => {
  const v = await boot(t);
  await commit(v);
  const failed = await propose(v, createBootstrapBlueprint(), async () => {
    throw new Error("probe failed");
  }).catch(err => {
    assert.match(err.message, /probe failed/);
    return { ok: false };
  });
  assert.equal(failed.ok, false);
  assert.deepEqual(
    [v.getSwapPhase().tag, v.workers.isAlive(2), v.getActiveGenId()],
    ["idle", false, 1],
  );
  v.rollbackGeneration();
  assert.equal(v.getActiveGenId(), 0);
});

test("the promoted worker sees live mode on its next invocation", async t => {
  const v = await boot(t);
  const bp = createBootstrapBlueprint();
  bp.modules.push({
    id: "probe", version: 1, caps: [],
    source: "export function mode(_, cap) { return cap.isShadow; }",
  });
  const probe = { moduleId: "probe", exportName: "mode" };
  await commit(v, bp, async (host, gen) => {
    const out = await host.invokeInGeneration(gen, 1, probe, {}, 5000);
    return { ok: out.ok && out.value === true };
  });
  const live = await v.launchPinnedStep(1, probe, {}).promise;
  assert.deepEqual(live, { ok: true, value: false });
});

test("reject ambiguous hook IDs or dispatch both resolved hooks exactly once", async t => {
  const v = await boot(t);
  const bp = buildTaggerEvolution(buildTaggerEvolution(createBootstrapBlueprint(), "A"), "B");
  const [a, b] = bp.contributions.filter(c => c.protocolId === "proto:turn-hook");
  b.id = a.id;
  b.priority = a.priority - 1;
  const result = await propose(v, bp);
  if (result.stage === "rejected_wellformed") {
    assert.equal(v.getActiveGenId(), 0);
    return;
  }
  assert.equal(result.stage, "committed", result.reason);
  const out = await turn(v, 1, "check hooks");
  assert.equal(out.ok, true, out.error);
  assert.deepEqual(out.value.hookTrace, ["tag:A", "tag:B"]);
});
