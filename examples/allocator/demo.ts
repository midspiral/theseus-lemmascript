import { fileURLToPath } from "node:url";

import { Vessel } from "../../src/vessel.ts";
import { EVOLVE_CAP, type Blueprint } from "../../src/types.ts";
import {
  ALL_ZEROS,
  AXIOM_SMUGGLER,
  BROKEN_HELPER_LEMMA,
  GEN0_GREEDY,
  HYBRID_NON_MONOTONIC,
  WINNING_LLM_EQUAL_SHARE,
  type AllocatorCandidate,
} from "./candidates.ts";
import { createAllocatorPreBootGate, createAllocatorShadowGate } from "./proof-gate.ts";

/**
 * Deterministic, self-contained demonstration of Theseus — no LLM required:
 *   - Gen 0 (`greedy`) is verified by `preBootGate` BEFORE booting.
 *   - The host seeds a fixed candidate repertoire in Session 1 durable state (4 negative controls
 *     plus verbatim LLM-authored `equal-share-v3`), then sends only ordinary workloads (`runAndReflect`).
 *   - Inside the Worker, `agent` logs each outcome to its durable `history` cell, detects starvation
 *     (`requests[i] > 0 && alloc[i] === 0` while budget >= positive requesters), and initiates
 *     `cap.call("evolve", ...)` itself — trying candidates from its repertoire (inline `lang: "ts"` +
 *     `meta.proofDfy`) until BOTH host gates (`preBootGate` formal Dafny + `shadowGate` empirical
 *     fairness) admit a replacement.
 *   - On the next workload turn, the agent runs on the newly committed generation with zero starvation
 *     and triggers no further evolution; rollback cleanly restores Gen 0 while preserving history.
 */

const AGENT_SOURCE = `
  function isStarved(requests, budget, alloc) {
    const pos = requests.filter(r => r > 0).length;
    if (pos === 0 || budget < pos) return false;
    return requests.some((r, i) => r > 0 && (alloc[i] ?? 0) === 0);
  }

  async function buildNextBlueprint(candidate, cap) {
    const bp = await cap.call("blueprint.get");
    const prevIds = new Set(bp.contributions.filter(c => c.protocolId === "proto:allocator").map(c => c.moduleId));
    return {
      modules: [
        ...bp.modules.filter(m => !prevIds.has(m.id)),
        {
          id: candidate.id,
          caps: [],
          lang: "ts",
          source: candidate.sourceTs,
          meta: { proofDfy: candidate.proofDfy },
        },
      ],
      protocols: bp.protocols,
      contributions: [
        ...bp.contributions.filter(c => c.protocolId !== "proto:allocator"),
        {
          id: "allocator-impl",
          protocolId: "proto:allocator",
          owner: candidate.id,
          priority: 100,
          moduleId: candidate.id,
          exportName: candidate.exportName ?? "allocate",
        },
      ],
    };
  }

  /** Ordinary workload turn: run allocator, record in durable history, reflect on starvation, and self-evolve if needed. */
  export async function runAndReflect(payload, cap) {
    const alloc = await cap.call("protocol.invoke", {
      protocolId: "proto:allocator",
      sessionId: cap.sessionId,
      payload: { requests: payload.requests, budget: payload.budget },
    });
    const history = (await cap.call("cell.get", { sessionId: cap.sessionId, name: "history" })) ?? [];
    const nextHistory = [...history, { genId: cap.genId, requests: payload.requests, budget: payload.budget, alloc }];
    await cap.call("cell.set", { sessionId: cap.sessionId, name: "history", value: nextHistory });

    const starved = isStarved(payload.requests, payload.budget, alloc);
    const evolutionAttempts = [];

    if (starved && !cap.shadow) {
      const candidates = (await cap.call("cell.get", { sessionId: cap.sessionId, name: "candidates" })) ?? [];
      for (const cand of candidates) {
        const nextBp = await buildNextBlueprint(cand, cap);
        const outcome = await cap.call("evolve", { blueprint: nextBp });
        evolutionAttempts.push({
          candidateId: cand.id,
          stage: outcome.stage,
          ok: outcome.ok,
          genId: outcome.genId,
          reason: outcome.reason ? String(outcome.reason).split("\\n")[0] : undefined,
        });
        if (outcome.ok) break;
      }
    }

    return {
      genId: cap.genId,
      alloc,
      historyLen: nextHistory.length,
      starvedDetected: starved,
      evolutionAttempts,
    };
  }

  /** Direct single-candidate proposal helper (used by targeted negative-control tests). */
  export async function proposeCandidate(candidate, cap) {
    const nextBp = await buildNextBlueprint(candidate, cap);
    return await cap.call("evolve", { blueprint: nextBp });
  }
`;

export function buildAllocatorBlueprint(cand: AllocatorCandidate): Blueprint {
  return {
    modules: [
      { id: "agent", caps: ["cap:state-read", "cap:state-write", EVOLVE_CAP], source: AGENT_SOURCE },
      { id: cand.id, caps: [], lang: "ts", source: cand.sourceTs, meta: { proofDfy: cand.proofDfy } },
    ],
    protocols: [
      { id: "proto:allocator", owner: "agent", policy: "unique" },
    ],
    contributions: [
      {
        id: "allocator-impl",
        protocolId: "proto:allocator",
        owner: cand.id,
        priority: 100,
        moduleId: cand.id,
        exportName: "allocate",
      },
    ],
  };
}

interface ReflectResult {
  genId: number;
  alloc: number[];
  historyLen: number;
  starvedDetected: boolean;
  evolutionAttempts: Array<{ candidateId: string; stage: string; ok: boolean; genId?: number; reason?: string }>;
}

async function main() {
  console.log("=== Theseus — Self-Reflective Proof-Carrying Allocator Demo ===\n");
  const vessel = new Vessel(buildAllocatorBlueprint(GEN0_GREEDY), {
    preBootGate: createAllocatorPreBootGate(),
    shadowGate: createAllocatorShadowGate(),
  });

  await vessel.boot();
  console.log("Gen 0 (greedy) verified via preBootGate and booted live on Node 24 Worker.");

  // Seed the Worker's candidate repertoire in Session 1 durable state; the host will only send workloads!
  vessel.writeCell(1, "candidates", [
    ALL_ZEROS,
    HYBRID_NON_MONOTONIC,
    AXIOM_SMUGGLER,
    BROKEN_HELPER_LEMMA,
    WINNING_LLM_EQUAL_SHARE,
  ]);

  // Turn 1: Ordinary workload triggers starvation on Gen 0 -> Worker detects starvation and
  // initiates `cap.call("evolve", ...)` across its pre-seeded candidate repertoire.
  const turn1 = await vessel.runStep<ReflectResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  if (!turn1.ok) throw new Error(turn1.error);
  console.log(
    `\nTurn 1 (pinned to Gen ${turn1.value.genId}): alloc=${JSON.stringify(turn1.value.alloc)} starvedDetected=${turn1.value.starvedDetected}`,
  );
  for (const att of turn1.value.evolutionAttempts) {
    console.log(`  - Worker proposed ${att.candidateId}: stage=${att.stage} ok=${att.ok}${att.genId !== undefined ? ` gen=${att.genId}` : ""}`);
    if (att.reason) console.log(`    reason: ${att.reason}`);
  }

  // Turn 2: Same workload now runs on the newly committed generation -> zero starvation, zero evolution!
  const turn2 = await vessel.runStep<ReflectResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [10, 10, 10], budget: 12 },
  ).promise;
  if (!turn2.ok) throw new Error(turn2.error);
  console.log(
    `\nTurn 2 (active Gen ${turn2.value.genId}): alloc=${JSON.stringify(turn2.value.alloc)} starvedDetected=${turn2.value.starvedDetected} evolutionAttempts=${turn2.value.evolutionAttempts.length}`,
  );

  // Pedagogical nuance: [1, 1, 10], 12 -> [1, 1, 4] (satisfies all 3 proved obligations, wastes 6 units)
  const nuance = await vessel.runStep<ReflectResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [1, 1, 10], budget: 12 },
  ).promise;
  if (nuance.ok) {
    console.log(`Pedagogical nuance ([1,1,10], 12 -> wastes 6 units): alloc=${JSON.stringify(nuance.value.alloc)}`);
  }

  // Unbrickable rollback to Gen 0 recovers full [1,1,10] allocation and leaves Gen 0 active!
  vessel.rollback(0);
  const rb = await vessel.runStep<ReflectResult>(
    1,
    { moduleId: "agent", exportName: "runAndReflect" },
    { requests: [1, 1, 10], budget: 12 },
  ).promise;
  if (rb.ok) {
    console.log(
      `After rollback to Gen ${rb.value.genId} ([1,1,10], 12): alloc=${JSON.stringify(rb.value.alloc)} activeGen=${vessel.getActiveGenId()} historyLen=${rb.value.historyLen}`,
    );
  }

  await vessel.shutdown();
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
