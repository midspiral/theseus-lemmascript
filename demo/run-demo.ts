import { Vessel } from "../src/runtime/vessel.ts";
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

function section(title: string) {
  console.log(`\n=== ${title} ===`);
}

async function shadowReplay(vessel: Vessel, candidateGenId: number) {
  const out = await vessel.invokeInGeneration<{ reply: string }>(
    candidateGenId,
    1,
    { moduleId: "core-agent", exportName: "runTurn" },
    { sessionId: 1, userMessage: "shadow-health-check" },
    500,
  );
  return out.ok ? { ok: true } : { ok: false, error: out.error };
}

async function main() {
  const bp0 = createBootstrapBlueprint();
  const vessel = new Vessel(bp0, {
    initialNotes: {
      "mission.md": "Refactor auth module without losing live session state.",
    },
    shadowRunner: shadowReplay,
    shadowTimeoutMs: 400,
  });
  await vessel.boot();

  try {
    section("1. Generation 0 (Bootstrap Keel) — Durable Live Session Starts");
    console.log("Live protocols in Gen 0:", vessel.introspectProtocols().map(p => `${p.id} (${p.policy})`));

    const t1 = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "read mission.md" },
    ).promise;
    console.log("Turn 1 (Gen 0):", t1.ok ? t1.value.reply : t1.error);

    const t2 = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "check test failures next" },
    ).promise;
    console.log("Turn 2 (Gen 0):", t2.ok ? t2.value.reply : t2.error);
    console.log("Durable transcript length:", vessel.log.readCell<ChatMessage[]>(1, "transcript")?.length);

    section("2. Open-Ended Self-Evolution (Gen 0 -> Gen 1) — Inventing a Brand-New Protocol");
    console.log("Agent invents `proto:compactor-strategy` (unknown to Gen 0) + `keep-last-n` strategy...");
    const bp1 = buildCompactorEvolution(bp0, 3);
    const evo1 = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "self-mod", exportName: "proposeEvolution" },
      { blueprint: bp1 },
    ).promise;
    console.log("Evolution outcome:", evo1.ok ? evo1.value : evo1.error);
    console.log("Live protocols in Gen 1:", vessel.introspectProtocols().map(p => `${p.id} (${p.policy})`));

    const t3 = await vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "continue debugging with live compaction" },
    ).promise;
    if (t3.ok) {
      console.log("Turn 3 (Gen 1):", t3.value.reply);
      console.log("Turn hook trace:", t3.value.hookTrace);
      console.log("Live session survived swap; transcript length after compaction:", t3.value.transcriptLen);
    }

    section("3. Monotone Capability Non-Escalation — Verified Kernel Rejects Escalation");
    const esc = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: buildEscalationEvolution(bp1, "cap:fs-write"),
    });
    console.log("Self-mod requesting unheld `cap:fs-write`:", esc);
    console.log("Active generation unchanged:", vessel.getActiveGenId());

    section("4. Faulty Self-Modification — Infinite-Loop Plugin Hard-Reclaimed in Shadow Isolate");
    const hang = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: buildFaultyHookEvolution(bp1, "infinite-loop"),
    });
    console.log("Infinite-loop proposal:", hang);
    console.log("Shadow worker alive after abort?", vessel.workers.isAlive(hang.genId!));
    console.log("Active generation still intact:", vessel.getActiveGenId());

    section("5. Zero-Cascade RCU 2-Version Coexistence + Multi-Hop Unbrickable Rollback");
    const slowPin = vessel.launchPinnedStep<any>(
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "slow 180" },
    );
    console.log(`Started slow step #${slowPin.step.stepId} pinned to Gen ${slowPin.step.genId}`);

    const bp2 = buildTaggerEvolution(bp1, "canary");
    await vessel.proposeAndEvolve({ proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS), blueprint: bp2 });
    const bp3 = buildTaggerEvolution(bp2, "stable");
    await vessel.proposeAndEvolve({ proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS), blueprint: bp3 });
    console.log(`Upgraded live while slow step still in flight -> active=Gen ${vessel.getActiveGenId()}, rollbackAnchor=Gen ${vessel.getRollbackGenId()}`);
    console.log(`Gen 1 worker still alive (RCU pin held)?`, vessel.workers.isAlive(1));

    const fastTurn = await vessel.launchPinnedStep<any>(
      2,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 2, userMessage: "session 2 runs immediately on Gen 3" },
    ).promise;
    if (fastTurn.ok) {
      console.log(`Session 2 ran on Gen ${fastTurn.value.genId} with hooks:`, fastTurn.value.hookTrace);
    }

    const slowDone = await slowPin.promise;
    console.log("Slow step finished cleanly on original Gen:", slowDone.ok ? slowDone.value.reply : slowDone.error);
    const reclaimed = await vessel.reclaimEligibleGenerations();
    console.log("RCU reclaimed drained generations:", reclaimed, "| Gen 1 alive?", vessel.workers.isAlive(1));

    vessel.rollbackGeneration();
    console.log(`Rollback #1 -> active=Gen ${vessel.getActiveGenId()}, rollbackAnchor=Gen ${vessel.getRollbackGenId()} (auto-fallback to Bootstrap Keel Gen 0!)`);
    vessel.rollbackGeneration();
    console.log(`Rollback #2 -> active=Gen ${vessel.getActiveGenId()}, rollbackAnchor=Gen ${vessel.getRollbackGenId()}`);

    const retracted = retractOwnerFromBlueprint(bp1, "compactor-host");
    console.log(
      "Verified owner retraction of `compactor-host` leaves protocols:",
      retracted.protocols.map(p => p.id),
    );
    console.log("Total durable voyage log events preserved:", vessel.log.length);
  } finally {
    await vessel.shutdown();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
