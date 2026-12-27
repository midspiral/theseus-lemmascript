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
 * Self-contained demonstration of Theseus Essence:
 *   - No bespoke submission loop, no temp `.ts` files on disk, no core knowledge of proofs.
 *   - Gen 0 is verified by `preBootGate` BEFORE booting.
 *   - A live Worker module proposes inline `lang: "ts"` + `meta.proofDfy` upgrades directly
 *     via `cap.call("evolve", ...)`.
 *   - Demonstrates the full 2x2 matrix (formal proof gate vs. empirical fairness gate),
 *     live session continuity, and unbrickable rollback to Gen 0.
 */

const AGENT_SOURCE = `
  export async function runAndRecord(payload, cap) {
    const alloc = await cap.call("protocol.invoke", {
      protocolId: "proto:allocator",
      sessionId: cap.sessionId,
      payload: { requests: payload.requests, budget: payload.budget },
    });
    const history = (await cap.call("cell.get", { sessionId: cap.sessionId, name: "history" })) ?? [];
    const next = [...history, { genId: cap.genId, requests: payload.requests, budget: payload.budget, alloc }];
    await cap.call("cell.set", { sessionId: cap.sessionId, name: "history", value: next });
    return { genId: cap.genId, alloc, historyLen: next.length };
  }

  export async function proposeCandidate(candidate, cap) {
    const bp = await cap.call("blueprint.get");
    const prevIds = new Set(bp.contributions.filter(c => c.protocolId === "proto:allocator").map(c => c.moduleId));
    const nextBp = {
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
          exportName: "allocate",
        },
      ],
    };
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

async function main() {
  console.log("=== Theseus Essence — Proof-Carrying Reflection Demo ===\n");
  const vessel = new Vessel(buildAllocatorBlueprint(GEN0_GREEDY), {
    preBootGate: createAllocatorPreBootGate(),
    shadowGate: createAllocatorShadowGate(),
  });

  await vessel.boot();
  console.log("Gen 0 (greedy) verified via preBootGate and booted live on Node 24 Worker.");

  const s0 = await vessel.runStep(1, { moduleId: "agent", exportName: "runAndRecord" }, { requests: [10, 10, 10], budget: 12 }).promise;
  console.log("Live Session 1 on Gen 0:", s0.ok ? s0.value : s0.error);

  const trials: Array<[string, AllocatorCandidate]> = [
    ["All-zeros (Pass Formal / Fail Empirical)", ALL_ZEROS],
    ["Hybrid < 6 (Fail Formal before boot / would Pass Empirical)", HYBRID_NON_MONOTONIC],
    ["Axiom smuggler (`assume false`)", AXIOM_SMUGGLER],
    ["Unreferenced broken helper (`--verify-included-files`)", BROKEN_HELPER_LEMMA],
    ["LLM-authored equal-share-v3 (Pass Formal / Pass Empirical)", WINNING_LLM_EQUAL_SHARE],
  ];

  for (const [label, cand] of trials) {
    const out = await vessel.runStep(1, { moduleId: "agent", exportName: "proposeCandidate" }, cand).promise;
    const ev = out.ok ? (out.value as { ok: boolean; stage: string; genId?: number; reason?: string }) : null;
    console.log(`\n- ${label}:`);
    console.log(`  stage=${ev?.stage ?? "err"} ok=${ev?.ok ?? false} activeGen=${vessel.getActiveGenId()}`);
    if (ev?.reason) console.log(`  reason=${ev.reason.split("\n")[0]}`);
  }

  const active = vessel.getActiveGenId();
  const s1 = await vessel.runStep(1, { moduleId: "agent", exportName: "runAndRecord" }, { requests: [10, 10, 10], budget: 12 }).promise;
  const nuance = await vessel.runStep(1, { moduleId: "agent", exportName: "runAndRecord" }, { requests: [1, 1, 10], budget: 12 }).promise;
  console.log(`\nLive Session 1 on committed Gen ${active} ([10,10,10], 12):`, s1.ok ? s1.value : s1.error);
  console.log("Pedagogical nuance ([1,1,10], 12 -> wastes 6 units):", nuance.ok ? nuance.value : nuance.error);

  vessel.rollback(0);
  const rb = await vessel.runStep(1, { moduleId: "agent", exportName: "runAndRecord" }, { requests: [10, 10, 10], budget: 12 }).promise;
  console.log("After rollback to Gen 0 ([10,10,10], 12):", rb.ok ? rb.value : rb.error);
  console.log("Durable Session 1 history entries preserved across swap + rollback:", (vessel.readCell<unknown[]>(1, "history") ?? []).length);

  await vessel.shutdown();
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
