import { Vessel } from "../src/runtime/vessel.ts";
import {
  BOOTSTRAP_AGENT_CAPS,
  buildEscalationEvolution,
  buildFaultyHookEvolution,
  buildTaggerEvolution,
  createBootstrapBlueprint,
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
    1000,
  );
  return out.ok ? { ok: true } : { ok: false, error: out.error };
}

async function main() {
  const bp0 = createBootstrapBlueprint();
  const vessel = new Vessel(bp0, {
    initialNotes: {
      "mission.md": "CRITICAL: Refactor auth module without losing live session state.",
    },
    shadowRunner: shadowReplay,
    shadowTimeoutMs: 1000,
  });
  await vessel.boot();

  const runTurn = (sessionId: number, userMessage: string) =>
    vessel.launchPinnedStep<any>(
      sessionId,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId, userMessage },
    ).promise;

  try {
    section("1. Generation 0 (Bootstrap Keel) — Ordinary Session Builds Growing Context");
    console.log("Live protocols in Gen 0:", vessel.introspectProtocols().map(p => `${p.id} (${p.policy})`));

    const t1 = await runTurn(1, "read mission.md");
    console.log("Turn 1 (Gen 0):", t1.ok ? t1.value.reply : t1.error);
    const t2 = await runTurn(1, "CRITICAL: keep auth token rotation atomic");
    console.log("Turn 2 (Gen 0):", t2.ok ? t2.value.reply : t2.error);
    const t3 = await runTurn(1, "review failing integration tests");
    console.log("Turn 3 (Gen 0):", t3.ok ? t3.value.reply : t3.error);
    console.log("Durable transcript length:", vessel.log.readCell<ChatMessage[]>(1, "transcript")?.length);

    section("2. Genuinely Agent-Driven Self-Evolution — Observe -> Shadow-Test -> Install -> Replace -> Retract");
    console.log("Turn 4 crosses context threshold (8 msgs); agent autonomously introspects & invents proto:compactor-strategy...");
    const t4 = await runTurn(1, "summarize our next debugging step");
    if (t4.ok) {
      console.log(`Turn 4 finished on RCU-pinned Gen ${t4.value.genId}:`, t4.value.reply);
    }
    console.log("Active generation now:", vessel.getActiveGenId(), "| Live protocols:", vessel.introspectProtocols().map(p => `${p.id} (${p.policy})`));

    const t5 = await runTurn(1, "continue refactoring auth handlers");
    if (t5.ok) {
      console.log(`Turn 5 (Gen ${t5.value.genId}) hooks:`, t5.value.hookTrace, "| transcriptLen:", t5.value.transcriptLen);
    }

    console.log("Agent replaces strategy on its own protocol with `keyword-compactor` (Gen 2)...");
    await runTurn(1, "CRITICAL: verify rollback safety before deploy");
    const tReplace = await runTurn(1, "replace compactor with keyword-preserving strategy");
    if (tReplace.ok) {
      console.log(`Replaced strategy -> active Gen ${vessel.getActiveGenId()}:`, tReplace.value.reply);
    }
    const t6 = await runTurn(1, "check auth rollout status");
    if (t6.ok) {
      console.log(`Turn 6 (Gen ${t6.value.genId}) hooks:`, t6.value.hookTrace);
    }

    console.log("Agent cleanly retracts `compactor-host` and its protocol via Dafny-verified retraction (Gen 3)...");
    const tRetract = await runTurn(1, "retract compactor");
    if (tRetract.ok) {
      console.log(`Retracted -> active Gen ${vessel.getActiveGenId()} | protocols:`, vessel.introspectProtocols().map(p => p.id));
    }

    section("3. Monotone Capability Non-Escalation — Verified Kernel Rejects Escalation");
    const currentBp = vessel.getBlueprint(vessel.getActiveGenId())!;
    const esc = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: buildEscalationEvolution(currentBp, "cap:fs-write"),
    });
    console.log("Self-mod requesting unheld `cap:fs-write`:", esc);
    console.log("Active generation unchanged:", vessel.getActiveGenId());

    section("4. Faulty Self-Modification — Infinite-Loop Plugin Hard-Reclaimed in Shadow Isolate");
    const hang = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: buildFaultyHookEvolution(currentBp, "infinite-loop"),
    });
    console.log("Infinite-loop proposal:", hang);
    console.log("Shadow worker alive after abort?", vessel.workers.isAlive(hang.genId!));
    console.log("Active generation still intact:", vessel.getActiveGenId());

    section("5. Zero-Cascade RCU 2-Version Coexistence + Multi-Hop Unbrickable Rollback");
    const latchBp = buildTaggerEvolution(currentBp, "held");
    latchBp.modules.push({
      id: "demo-latch",
      version: 1,
      caps: [],
      source: `
        const entered = Promise.withResolvers();
        const released = Promise.withResolvers();
        export function waitEntered() { return entered.promise; }
        export function release() { released.resolve(); return true; }
        export async function hold(_payload, cap) {
          entered.resolve(true);
          await released.promise;
          return { servedByGen: cap.genId };
        }
      `,
    });
    const evoHeld = await vessel.proposeAndEvolve({
      proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
      blueprint: latchBp,
    });
    const heldGen = evoHeld.genId!;

    const heldPin = vessel.launchPinnedStep<any>(
      1,
      { moduleId: "demo-latch", exportName: "hold" },
      {},
    );
    await vessel.invokeInGeneration(heldGen, 1, { moduleId: "demo-latch", exportName: "waitEntered" }, {}, 5000);
    console.log(`Pinned step #${heldPin.step.stepId} deterministically held inside Gen ${heldGen}`);

    const bpNext1 = buildTaggerEvolution(latchBp, "canary");
    await vessel.proposeAndEvolve({ proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS), blueprint: bpNext1 });
    const bpNext2 = buildTaggerEvolution(bpNext1, "stable");
    await vessel.proposeAndEvolve({ proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS), blueprint: bpNext2 });
    console.log(`Upgraded live twice while step held -> active=Gen ${vessel.getActiveGenId()}, rollbackAnchor=Gen ${vessel.getRollbackGenId()}`);
    console.log(`Gen ${heldGen} worker still alive (RCU pin held)?`, vessel.workers.isAlive(heldGen));

    const fastTurn = await runTurn(2, "session 2 runs immediately on newest generation");
    if (fastTurn.ok) {
      console.log(`Session 2 ran on Gen ${fastTurn.value.genId} with hooks:`, fastTurn.value.hookTrace);
    }

    await vessel.invokeInGeneration(heldGen, 1, { moduleId: "demo-latch", exportName: "release" }, {}, 5000);
    const heldDone = await heldPin.promise;
    console.log("Held step finished cleanly on original Gen:", heldDone.ok ? heldDone.value : heldDone.error);
    const reclaimed = await vessel.reclaimEligibleGenerations();
    console.log("RCU reclaimed drained generations:", reclaimed, `| Gen ${heldGen} alive?`, vessel.workers.isAlive(heldGen));

    vessel.rollbackGeneration();
    console.log(`Rollback #1 -> active=Gen ${vessel.getActiveGenId()}, rollbackAnchor=Gen ${vessel.getRollbackGenId()} (auto-fallback to Bootstrap Keel Gen 0!)`);
    vessel.rollbackGeneration();
    console.log(`Rollback #2 -> active=Gen ${vessel.getActiveGenId()}, rollbackAnchor=Gen ${vessel.getRollbackGenId()}`);
    console.log("Total durable voyage log events preserved:", vessel.log.length);
  } finally {
    await vessel.shutdown();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
