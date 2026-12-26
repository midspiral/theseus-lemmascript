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
  /rollback    Roll back one generation and reclaim eligible Worker isolates
  /transcript  Show durable session transcript summary
  /notes       List notes in the host note store
  /help        Show this help message
  /quit        Shut down all Worker Threads and exit
  Ctrl+C       Abort an in-flight/hung turn and return to the prompt (press while idle to exit)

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
    abortGraceMs: 300,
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
  console.log("Type a message, /help for commands, or press Ctrl+C during a hung turn to abort & recover.\n");

  const rl = createInterface({ input, output });
  let activeTurn: { abort(): void } | null = null;
  let promptAbort: AbortController | null = null;
  let exitRequested = false;

  // Handle Ctrl+C / SIGINT cleanly:
  // - If a turn is running (even hung in an uncooperative tool), immediately fence & abort it
  //   so the operator returns to the prompt for `/rollback` or `/quit`.
  // - If idle at the prompt, abort the pending `rl.question()` via `promptAbort` so the REPL
  //   breaks out of its loop, shuts down all Worker Threads, and exits cleanly with code 0.
  const onSigint = () => {
    if (activeTurn) {
      console.log("\n[aborting in-flight turn (fencing host effects, grace=300ms)...]");
      activeTurn.abort();
      return;
    }
    if (exitRequested) return;
    exitRequested = true;
    console.log("\nShutting down...");
    promptAbort?.abort();
    rl.close();
  };
  process.on("SIGINT", onSigint);
  rl.on("SIGINT", onSigint);

  try {
    while (!exitRequested) {
      let line: string;
      promptAbort = new AbortController();
      try {
        line = await rl.question(`[gen ${vessel.getActiveGenId()}] you> `, {
          signal: promptAbort.signal,
        });
      } catch {
        break;
      } finally {
        promptAbort = null;
      }
      if (exitRequested) break;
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
          const label = m.toolName
            ? `tool:${m.toolName}`
            : m.toolCalls?.length
              ? `assistant->tools(${m.toolCalls.map(c => c.toolName).join(",")})`
              : m.role;
          const body = m.content || (m.toolCalls ? JSON.stringify(m.toolCalls) : "");
          console.log(`  [G${m.genId} ${label}] ${body.slice(0, 140)}`);
        }
        continue;
      }
      if (trimmed === "/rollback") {
        try {
          const from = vessel.getActiveGenId();
          vessel.rollbackGeneration();
          const reclaimed = await vessel.reclaimEligibleGenerations();
          const reclaimedSuffix = reclaimed.length > 0 ? `, reclaimed=[${reclaimed.map(id => `G${id}`).join(", ")}]` : "";
          console.log(
            `Rolled back G${from} -> G${vessel.getActiveGenId()} (next rollbackAnchor=${vessel.getRollbackGenId()}${reclaimedSuffix})`,
          );
        } catch (err) {
          console.log(`Rollback rejected: ${err instanceof Error ? err.message : String(err)}`);
        }
        continue;
      }

      const beforeGen = vessel.getActiveGenId();
      const launched = vessel.launchPinnedStep<{
        reply: string;
        genId: number;
        transcriptLen: number;
        hookTrace: string[];
        toolHistory?: Array<{ toolName: string; output: unknown }>;
      }>(
        1,
        { moduleId: "core-agent", exportName: "runTurn" },
        { sessionId: 1, userMessage: trimmed },
      );
      activeTurn = launched;
      const res = await launched.promise;
      activeTurn = null;

      const afterGen = vessel.getActiveGenId();
      if (afterGen !== beforeGen) {
        console.log(`  ★ Evolved live: Gen ${beforeGen} -> Gen ${afterGen} (next turn runs on Gen ${afterGen})`);
      }

      if (!res.ok) {
        if (res.aborted) {
          console.log(`[aborted] ${res.error} (host effects fenced; run /rollback to reclaim a bad generation)\n`);
        } else {
          console.log(`[error] ${res.error}\n`);
        }
        continue;
      }

      const { reply, genId, hookTrace, toolHistory } = res.value;
      if (hookTrace.length > 0) {
        console.log(`  hooks: ${hookTrace.join(" -> ")}`);
      }
      if (toolHistory && toolHistory.length > 0) {
        for (const call of toolHistory) {
          const formatted = JSON.stringify(call.output) ?? "undefined";
          console.log(`  tool ${call.toolName}: ${formatted.slice(0, 180)}`);
        }
      }
      console.log(`[gen ${genId}] theseus> ${reply}\n`);
    }
  } finally {
    process.off("SIGINT", onSigint);
    rl.off("SIGINT", onSigint);
    promptAbort?.abort();
    rl.close();
    await vessel.shutdown();
    input.pause();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
