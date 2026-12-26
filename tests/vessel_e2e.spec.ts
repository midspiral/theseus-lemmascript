import test from "node:test";
import assert from "node:assert/strict";
import { Vessel, PROPOSE_CAP, ROOT_CAP } from "../src/runtime/vessel.ts";
import {
  BOOTSTRAP_AGENT_CAPS,
  buildCompactorEvolution,
  buildEscalationEvolution,
  buildFaultyHookEvolution,
  buildTaggerEvolution,
  createBootstrapBlueprint,
  retractOwnerFromBlueprint,
} from "../src/plugins/blueprints.ts";
import type { ChatMessage } from "../src/runtime/types.ts";

/** Helper: shadow replay recent turn against candidate generation under isolated shadow state cells. */
async function replayTurnInShadow(vessel: Vessel, candidateGenId: number) {
  const out = await vessel.invokeInGeneration<{ reply: string; hookTrace: string[] }>(
    candidateGenId,
    1,
    { moduleId: "core-agent", exportName: "runTurn" },
    { sessionId: 1, userMessage: "shadow-probe" },
    600,
  );
  if (!out.ok) return { ok: false, error: out.error };
  return { ok: true };
}

test("1. Open-ended self-extension: agent invents brand-new proto:compactor-strategy mid-session without losing live state", async () => {
  const bp0 = createBootstrapBlueprint();
  const vessel = new Vessel(bp0, {
    initialNotes: { "README.md": "Theseus keeps the voyage alive." },
    shadowRunner: replayTurnInShadow,
    shadowTimeoutMs: 600,
  });
  await vessel.boot();

  try {
    // Turns 1 & 2 on Generation 0 build up durable session transcript
    const t1 = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "read README.md" },
    ).promise;
    assert.equal(t1.ok, true);
    assert.equal(t1.value.genId, 0);
    assert.match(t1.value.reply, /Theseus keeps the voyage alive/);

    const t2 = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "second message before evolution" },
    ).promise;
    assert.equal(t2.ok, true);

    const beforeTranscript = vessel.log.readCell<ChatMessage[]>(1, "transcript")!;
    assert.equal(beforeTranscript.length, 5); // user, tool, assistant, user, assistant

    // Agent introspects live protocols from inside user space: no compactor exists in Gen 0
    const inspect0 = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "inspect" },
    ).promise;
    assert.equal(inspect0.ok, true);
    assert.equal(
      vessel.introspectProtocols().some(p => p.id === "proto:compactor-strategy"),
      false,
    );

    // Agent proposes Gen 1 inventing `proto:compactor-strategy` + strategy plugin via user-space `propose_evolution`!
    const bp1 = buildCompactorEvolution(bp0, 3);
    const evoCall = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "self-mod", exportName: "proposeEvolution" },
      { blueprint: bp1 },
    ).promise;
    assert.equal(evoCall.ok, true);
    assert.equal(evoCall.value.ok, true);
    assert.equal(evoCall.value.stage, "committed");
    assert.equal(vessel.getActiveGenId(), 1);
    assert.equal(vessel.getRollbackGenId(), 0);

    // Confirm shadow replay did NOT pollute live transcript!
    const afterSwapTranscript = vessel.log.readCell<ChatMessage[]>(1, "transcript")!;
    assert.equal(
      afterSwapTranscript.some(m => m.content === "shadow-probe"),
      false,
      "Shadow replay must never mutate live session cells",
    );

    // Turn 4 runs seamlessly on Gen 1 against the SAME live session, now compacted by the new open protocol!
    const t4 = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "turn after compactor evolution" },
    ).promise;
    assert.equal(t4.ok, true);
    assert.equal(t4.value.genId, 1);
    assert.ok(t4.value.hookTrace.some((h: string) => h.startsWith("compactor:keep-last-n-strat")));
    assert.equal(t4.value.transcriptLen, 5); // [compacted summary] + 3 kept + assistant reply

    // Verify owner-keyed relational retraction cleanly removes `compactor-host` and its protocol
    const bpRetracted = retractOwnerFromBlueprint(bp1, "compactor-host");
    assert.equal(
      bpRetracted.protocols.some(p => p.id === "proto:compactor-strategy"),
      false,
    );
    assert.equal(
      bpRetracted.contributions.some(c => c.protocolId === "proto:compactor-strategy"),
      false,
    );
  } finally {
    await vessel.shutdown();
  }
});

test("2. Monotone capability non-escalation: self-mod cannot grant unheld cap:fs-write or cap:root", async () => {
  const bp0 = createBootstrapBlueprint();
  const vessel = new Vessel(bp0, { shadowRunner: replayTurnInShadow });
  await vessel.boot();

  try {
    // Horizontal escalation: `self-mod` lacks `cap:fs-write`
    const resWrite = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: buildEscalationEvolution(bp0, "cap:fs-write"),
    });
    assert.equal(resWrite.ok, false);
    assert.equal(resWrite.stage, "rejected_caps");
    assert.equal(vessel.getActiveGenId(), 0);

    // Vertical escalation: nobody non-root can grant `cap:root`
    const resRoot = await vessel.proposeAndEvolve({
      proposerCaps: new Set([...BOOTSTRAP_AGENT_CAPS, ROOT_CAP]),
      blueprint: buildEscalationEvolution(bp0, ROOT_CAP),
    });
    assert.equal(resRoot.ok, false);
    assert.equal(resRoot.stage, "rejected_caps");
    assert.equal(vessel.getActiveGenId(), 0);
  } finally {
    await vessel.shutdown();
  }
});

test("3. Faulty self-modification isolation: crashing and infinite-looping plugins fail shadow test and get hard-reclaimed", async () => {
  const bp0 = createBootstrapBlueprint();
  const vessel = new Vessel(bp0, {
    shadowRunner: replayTurnInShadow,
    shadowTimeoutMs: 250,
  });
  await vessel.boot();

  try {
    // Case A: plugin throws during shadow replay
    const resCrash = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: buildFaultyHookEvolution(bp0, "crash"),
    });
    assert.equal(resCrash.ok, false);
    assert.equal(resCrash.stage, "shadow_failed");
    assert.equal(vessel.getActiveGenId(), 0);
    assert.equal(vessel.workers.isAlive(resCrash.genId!), false, "Crashed shadow worker must be terminated");

    // Case B: plugin hangs in `while (true) {}` — hard-terminated by Worker timeout!
    const resLoop = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: buildFaultyHookEvolution(bp0, "infinite-loop"),
    });
    assert.equal(resLoop.ok, false);
    assert.equal(resLoop.stage, "shadow_failed");
    assert.equal(vessel.getActiveGenId(), 0);
    assert.equal(vessel.workers.isAlive(resLoop.genId!), false, "Infinite-loop shadow worker must be hard-killed");

    // Live Gen 0 session is completely unaffected
    const liveTurn = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "still alive after faulty proposals" },
    ).promise;
    assert.equal(liveTurn.ok, true);
    assert.equal(liveTurn.value.genId, 0);
  } finally {
    await vessel.shutdown();
  }
});

test("4. RCU 2-version coexistence & multi-hop unbrickable rollback without cascading teardown", async () => {
  const bp0 = createBootstrapBlueprint();
  const vessel = new Vessel(bp0, { shadowRunner: replayTurnInShadow, shadowTimeoutMs: 600 });
  await vessel.boot();

  try {
    const bp1 = buildTaggerEvolution(bp0, "v1");
    const evo1 = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: bp1,
    });
    assert.equal(evo1.ok, true);
    assert.equal(vessel.getActiveGenId(), 1);

    // Start a slow tool call pinned to Generation 1 (Session 1)
    const slowPin = vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "slow 180" },
    );
    assert.equal(slowPin.step.genId, 1);

    // While Session 1 is mid-flight on Gen 1, evolve TWICE (Gen 1 -> Gen 2 -> Gen 3)!
    const bp2 = buildTaggerEvolution(bp1, "v2");
    const evo2 = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: bp2,
    });
    assert.equal(evo2.ok, true);
    assert.equal(vessel.getActiveGenId(), 2);

    const bp3 = buildTaggerEvolution(bp2, "v3");
    const evo3 = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: bp3,
    });
    assert.equal(evo3.ok, true);
    assert.equal(vessel.getActiveGenId(), 3);
    assert.equal(vessel.getRollbackGenId(), 2);

    // RCU GUARANTEE: Even though Gen 1 is neither active (3) nor rollback anchor (2),
    // its Worker MUST stay alive while `slowPin` is in flight!
    assert.equal(vessel.workers.isAlive(1), true, "RCU must keep Gen 1 alive while step is pinned");

    // Meanwhile Session 2 runs concurrently on Gen 3 immediately (zero cascade!)
    const fastTurn = await vessel.launchPinnedStep<any>(
      2,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 2, userMessage: "concurrent turn on gen 3" },
    ).promise;
    assert.equal(fastTurn.ok, true);
    assert.equal(fastTurn.value.genId, 3);
    assert.deepEqual(fastTurn.value.hookTrace, ["tag:v1", "tag:v2", "tag:v3"]);

    // Wait for slow step on Gen 1 to finish cleanly
    const slowRes = await slowPin.promise;
    assert.equal(slowRes.ok, true);
    assert.equal(slowRes.value.genId, 1);
    assert.match(slowRes.value.reply, /"servedByGen":1/);

    // Now that Gen 1 has 0 pinned steps, RCU reclaims Gen 1 cleanly!
    const reclaimed = await vessel.reclaimEligibleGenerations();
    assert.deepEqual(reclaimed, [1]);
    assert.equal(vessel.workers.isAlive(1), false);

    // Multi-hop UNBRICKABLE ROLLBACK: Gen 3 -> Gen 2 (parent Gen 1 was reclaimed, so next anchor auto-falls back to Bootstrap Keel Gen 0!)
    vessel.rollbackGeneration();
    assert.equal(vessel.getActiveGenId(), 2);
    assert.equal(vessel.getRollbackGenId(), 0, "Multi-hop rollback must fall back to unbrickable Gen 0 keel");

    // Rollback again Gen 2 -> Gen 0!
    vessel.rollbackGeneration();
    assert.equal(vessel.getActiveGenId(), 0);
    assert.equal(vessel.getRollbackGenId(), -1);
    assert.equal(vessel.workers.isAlive(0), true);

    // Session 1 & Session 2 durable transcripts survived all 3 upgrades + 2 rollbacks!
    assert.ok((vessel.log.readCell<ChatMessage[]>(1, "transcript")?.length ?? 0) >= 2);
    assert.ok((vessel.log.readCell<ChatMessage[]>(2, "transcript")?.length ?? 0) >= 2);
    assert.ok(PROPOSE_CAP.length > 0);
  } finally {
    await vessel.shutdown();
  }
});
