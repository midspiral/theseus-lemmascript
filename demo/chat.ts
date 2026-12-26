import { createInterface } from "node:readline/promises";
import { stdin as input, stdout as output } from "node:process";
import { Vessel } from "../src/runtime/vessel.ts";
import { createBootstrapBlueprint } from "../src/plugins/blueprints.ts";
import type { ChatMessage } from "../src/runtime/types.ts";

function printHelp() {
  console.log(`
Commands:
  /gen         Show active generation, rollback anchor, and live Worker isolates
  /protocols   List all live open protocols and priority-ordered contributors
  /rollback    Roll back one generation via the verified rollback anchor
  /transcript  Show durable session transcript summary
  /notes       List notes in the host note store
  /help        Show this help message
  /quit        Shut down all Worker Threads and exit

Ideas to try with the live model:
  - Read mission.md and list your live open protocols.
  - Install a context compactor using propose_evolution (scenario: "compactor").
  - Write a new proto:tool called "word_count" as inline ESM, install it, and use it next turn.
  - Mint a brand-new proto:redact turn-hook that masks email addresses before they reach you.
  - Try requesting cap:fs-write or cap:root in a new module to see the verified kernel reject it.
`);
}

function printProtocols(vessel: Vessel) {
  const protos = vessel.introspectProtocols();
  console.log(`\nLive protocols (Gen ${vessel.getActiveGenId()}):`);
  for (const p of protos) {
    const contribs = p.contributors
      .map(c => `${c.id}[p=${c.priority} -> ${c.target.moduleId}.${c.target.exportName}]`)
      .join(", ");
    console.log(`  - ${p.id} (${p.policy}, owner=${p.owner}): ${contribs || "(none)"}`);
  }
  console.log();
}

async function main() {
  if (!process.env.OPENAI_API_KEY || !process.env.OPENAI_MODEL) {
    console.error("Missing OPENAI_API_KEY or OPENAI_MODEL. Configure .env (see .env.example) and run: npm run chat");
    process.exit(1);
  }

  const model = process.env.OPENAI_MODEL;
  const bp0 = createBootstrapBlueprint({ useApiLlm: true });
  const vessel = new Vessel(bp0, {
    initialNotes: {
      "mission.md": "CRITICAL: Refactor auth module without losing live session state across upgrades.",
      "notes.md": "Try inventing a new tool or turn-hook protocol, or test capability rejection and rollback.",
    },
    bootTimeoutMs: 5000,
    shadowTimeoutMs: 3000,
    shadowRunner: async (host, candidateGenId) => {
      const res = await host.invokeInGeneration<{ reply: string }>(
        candidateGenId,
        9,
        { moduleId: "core-agent", exportName: "runTurn" },
        { sessionId: 9, userMessage: "shadow-health-check" },
        3000,
      );
      return res.ok ? { ok: true } : { ok: false, error: res.error };
    },
  });

  await vessel.boot();
  console.log(`Theseus interactive live LLM session (model=${model}, activeGen=0, rollbackAnchor=-1)`);
  console.log("Type a message, or /help for commands and live self-evolution ideas.\n");

  const rl = createInterface({ input, output });
  try {
    while (true) {
      let line: string;
      try {
        line = await rl.question(`[gen ${vessel.getActiveGenId()}] you> `);
      } catch {
        break;
      }
      const trimmed = line.trim();
      if (!trimmed) continue;

      if (trimmed === "/quit" || trimmed === "/exit") break;
      if (trimmed === "/help") {
        printHelp();
        continue;
      }
      if (trimmed === "/gen") {
        const liveGens = [...vessel.getAllGenRecords().values()]
          .filter(g => !g.terminated)
          .map(g => `G${g.genId}${g.reclaiming ? "(reclaiming)" : ""}${vessel.workers.isAlive(g.genId) ? "" : "(no-worker)"}`);
        console.log(
          `activeGen=${vessel.getActiveGenId()}, rollbackAnchor=${vessel.getRollbackGenId()}, swap=${vessel.getSwapPhase().tag}, live=[${liveGens.join(", ")}]`,
        );
        continue;
      }
      if (trimmed === "/protocols") {
        printProtocols(vessel);
        continue;
      }
      if (trimmed === "/notes") {
        for (const [k, v] of vessel.notes.entries()) {
          console.log(`  ${k}: ${v}`);
        }
        continue;
      }
      if (trimmed === "/transcript") {
        const msgs = vessel.log.readCell<ChatMessage[]>(1, "transcript") ?? [];
        console.log(`Durable transcript (${msgs.length} messages):`);
        for (const m of msgs.slice(-10)) {
          const label = m.toolName ? `tool:${m.toolName}` : m.role;
          console.log(`  [G${m.genId} ${label}] ${m.content.slice(0, 140)}`);
        }
        continue;
      }
      if (trimmed === "/rollback") {
        try {
          const from = vessel.getActiveGenId();
          vessel.rollbackGeneration();
          console.log(
            `Rolled back G${from} -> G${vessel.getActiveGenId()} (next rollbackAnchor=${vessel.getRollbackGenId()})`,
          );
        } catch (err) {
          console.log(`Rollback rejected: ${err instanceof Error ? err.message : String(err)}`);
        }
        continue;
      }

      const beforeGen = vessel.getActiveGenId();
      const res = await vessel.launchPinnedStep<{
        reply: string;
        genId: number;
        transcriptLen: number;
        hookTrace: string[];
        toolHistory?: Array<{ toolName: string; output: unknown }>;
      }>(
        1,
        { moduleId: "core-agent", exportName: "runTurn" },
        { sessionId: 1, userMessage: trimmed },
      ).promise;

      if (!res.ok) {
        console.log(`[error] ${res.error}\n`);
        continue;
      }

      const { reply, genId, hookTrace, toolHistory } = res.value;
      if (hookTrace.length > 0) {
        console.log(`  hooks: ${hookTrace.join(" -> ")}`);
      }
      if (toolHistory && toolHistory.length > 0) {
        for (const call of toolHistory) {
          console.log(`  tool ${call.toolName}: ${JSON.stringify(call.output).slice(0, 180)}`);
        }
      }
      const afterGen = vessel.getActiveGenId();
      if (afterGen !== beforeGen) {
        console.log(`  ★ Evolved live: Gen ${beforeGen} -> Gen ${afterGen} (next turn runs on Gen ${afterGen})`);
      }
      console.log(`[gen ${genId}] theseus> ${reply}\n`);
    }
  } finally {
    rl.close();
    await vessel.shutdown();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
