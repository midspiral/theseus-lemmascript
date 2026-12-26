import test from "node:test";
import assert from "node:assert/strict";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { runQuintMBT } from "../../lemmascript-quint/dist/connect.js";
import { Vessel } from "../src/runtime/vessel.ts";
import { createBootstrapBlueprint } from "../src/plugins/blueprints.ts";
import type { GenRecord, InFlightStep, SwapPhase } from "../src/kernel/keel.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const SPEC_PATH = join(__dirname, "../specs/keel.qnt");

interface ProjectedState {
  gens: Map<number, GenRecord>;
  nextGenId: number;
  activeGenId: number;
  rollbackGenId: number;
  swap: SwapPhase;
  steps: InFlightStep[];
  nextStepId: number;
  logLen: number;
}

function decodeSwap(raw: unknown): SwapPhase {
  const obj = raw as { tag: string; value?: { candidateId: number } };
  if (obj.tag === "Idle") return { tag: "idle" };
  if (obj.tag === "Staged") return { tag: "staged", candidateId: Number(obj.value!.candidateId) };
  if (obj.tag === "Shadow") return { tag: "shadow", candidateId: Number(obj.value!.candidateId) };
  throw new Error(`Unexpected SwapPhase variant: ${JSON.stringify(raw)}`);
}

function extractSpecState(decoded: Record<string, unknown>): ProjectedState {
  const rawGens = decoded.gens as Map<number, GenRecord>;
  const gens = new Map<number, GenRecord>();
  for (const [k, v] of rawGens.entries()) {
    gens.set(Number(k), {
      genId: Number(v.genId),
      parentId: Number(v.parentId),
      wellFormed: Boolean(v.wellFormed),
      capsSafe: Boolean(v.capsSafe),
      shadowPassed: Boolean(v.shadowPassed),
      committed: Boolean(v.committed),
      reclaiming: Boolean(v.reclaiming),
      terminated: Boolean(v.terminated),
    });
  }
  const rawSteps = decoded.steps as InFlightStep[];
  const steps: InFlightStep[] = rawSteps.map(s => ({
    stepId: Number(s.stepId),
    sessionId: Number(s.sessionId),
    genId: Number(s.genId),
    status: s.status,
  }));

  return {
    gens,
    nextGenId: Number(decoded.nextGenId),
    activeGenId: Number(decoded.activeGenId),
    rollbackGenId: Number(decoded.rollbackGenId),
    swap: decodeSwap(decoded.swap),
    steps,
    nextStepId: Number(decoded.nextStepId),
    logLen: Number(decoded.logLen),
  };
}

function projectVessel(vessel: Vessel): ProjectedState {
  return {
    gens: vessel.getAllGenRecords(),
    nextGenId: vessel.getNextGenId(),
    activeGenId: vessel.getActiveGenId(),
    rollbackGenId: vessel.getRollbackGenId(),
    swap: vessel.getSwapPhase(),
    steps: vessel.getInFlightSteps().map(s => ({ ...s })),
    nextStepId: vessel.getNextStepId(),
    logLen: vessel.log.length,
  };
}

function createVesselDriver(useWorkers: boolean) {
  let vessel!: Vessel;
  const pendingTerminations = new Map<number, Promise<void>>();
  const bootstrap = createBootstrapBlueprint();
  const minimalWorkerBp = {
    modules: [
      { id: "echo", version: 1, caps: [], source: `export async function ping(x) { return x; }` },
    ],
    protocols: [{ id: "proto:ping", owner: "echo", policy: "unique" as const, requiredCap: "" }],
    contributions: [
      {
        id: "ping",
        protocolId: "proto:ping",
        owner: "echo",
        priority: 1,
        target: { moduleId: "echo", version: 1, exportName: "ping" },
      },
    ],
  };

  return {
    async step(action: string, picks: Record<string, unknown>) {
      switch (action) {
        case "init": {
          await Promise.allSettled([...pendingTerminations.values()]);
          pendingTerminations.clear();
          if (vessel) await vessel.shutdown();
          vessel = new Vessel(useWorkers ? minimalWorkerBp : bootstrap, { useWorkers });
          if (useWorkers) await vessel.boot();
          return;
        }
        case "stageGeneration": {
          const baseGenId = Number(picks.baseGenId);
          const proposerCaps = picks.proposerCaps as Set<string>;
          const requestedCaps = picks.requestedCaps as Set<string>;
          const wellFormed = Boolean(picks.wellFormed);
          const candId = vessel.stageGeneration({
            baseGenId,
            proposerCaps,
            requestedCapsUnion: requestedCaps,
            wellFormedOverride: wellFormed,
          });
          if (useWorkers) {
            const res = await vessel.workers.spawnGeneration(candId, minimalWorkerBp, {
              isShadow: true,
            });
            assert.equal(res.ok, true, `Shadow worker for gen ${candId} must boot`);
          }
          return;
        }
        case "beginShadow": {
          vessel.beginShadow(Number(picks.candId));
          return;
        }
        case "shadowPass": {
          const swap = vessel.getSwapPhase();
          assert.equal(swap.tag, "shadow");
          vessel.markShadowPassed(swap.candidateId);
          return;
        }
        case "commitGeneration": {
          vessel.commitGeneration(Number(picks.candId));
          return;
        }
        case "abortSwap": {
          vessel.abortSwap();
          return;
        }
        case "rollbackGeneration": {
          vessel.rollbackGeneration(Number(picks.targetId));
          return;
        }
        case "startStep": {
          const step = vessel.startStep(Number(picks.sessionId));
          if (useWorkers) {
            const out = await vessel.invokeInGeneration(
              step.genId,
              step.sessionId,
              { moduleId: "echo", exportName: "ping" },
              { stepId: step.stepId },
            );
            assert.equal(out.ok, true, `Pinned step ${step.stepId} on gen ${step.genId} must run`);
          }
          return;
        }
        case "abortStep": {
          const idx = Number(picks.idx);
          const step = vessel.getInFlightSteps()[idx];
          assert.ok(step, `Expected step at index ${idx}`);
          vessel.abortStep(step.stepId);
          return;
        }
        case "finishStep": {
          const idx = Number(picks.idx);
          const step = vessel.getInFlightSteps()[idx];
          assert.ok(step, `Expected step at index ${idx}`);
          vessel.finishStep(step.stepId);
          return;
        }
        case "beginTerminateGeneration": {
          const gid = Number(picks.gid);
          vessel.beginTerminateGeneration(gid);
          if (useWorkers) {
            // Kick off real Worker termination WITHOUT awaiting — allows rollbacks & upgrades
            // to interleave BEFORE `completeTerminateGeneration` runs!
            pendingTerminations.set(gid, vessel.workers.terminateGeneration(gid));
          }
          return;
        }
        case "completeTerminateGeneration": {
          const gid = Number(picks.gid);
          const pending = pendingTerminations.get(gid);
          if (pending) {
            await pending;
            pendingTerminations.delete(gid);
          }
          vessel.completeTerminateGeneration(gid);
          if (useWorkers) {
            assert.equal(vessel.workers.isAlive(gid), false, `Worker ${gid} must be terminated`);
          }
          return;
        }
        default:
          throw new Error(`Unhandled Quint MBT action: ${action}`);
      }
    },
    getState() {
      return projectVessel(vessel);
    },
    async cleanup() {
      await Promise.allSettled([...pendingTerminations.values()]);
      pendingTerminations.clear();
      if (vessel) await vessel.shutdown();
    },
  };
}

const ALL_ACTIONS = [
  "stageGeneration",
  "beginShadow",
  "shadowPass",
  "commitGeneration",
  "abortSwap",
  "rollbackGeneration",
  "startStep",
  "abortStep",
  "finishStep",
  "beginTerminateGeneration",
  "completeTerminateGeneration",
];

test("Live Quint MBT against Vessel control plane (60 traces, all 11 actions incl. split-phase reclaim)", async () => {
  const report = await runQuintMBT<ProjectedState>({
    spec: SPEC_PATH,
    main: "keel",
    invariant: "KeelSafety",
    nTraces: 60,
    maxSteps: 30,
    seed: "0x735e01",
    backend: "typescript",
    decode: { bigint: "number", sets: "set", maps: "map" },
    requiredActions: ALL_ACTIONS,
    createDriver: () => createVesselDriver(false),
    extractSpecState,
  });

  assert.equal(report.tracesReplayed, 60);
  assert.ok(report.totalSteps >= 500);
  console.log(
    `[MBT control-plane] ${report.tracesReplayed} traces, ${report.totalSteps} steps, actions:`,
    report.actionCounts,
  );
});

test("Live Quint MBT against real Node Worker Threads (16 traces, overlapping async worker reclamation)", async () => {
  const drivers: Array<ReturnType<typeof createVesselDriver>> = [];
  try {
    const report = await runQuintMBT<ProjectedState>({
      spec: SPEC_PATH,
      main: "keel",
      invariant: "KeelSafety",
      nTraces: 16,
      maxSteps: 22,
      seed: "0x735e02",
      backend: "typescript",
      decode: { bigint: "number", sets: "set", maps: "map" },
      createDriver: () => {
        const d = createVesselDriver(true);
        drivers.push(d);
        return d;
      },
      extractSpecState,
    });
    assert.equal(report.tracesReplayed, 16);
    console.log(
      `[MBT real-workers] ${report.tracesReplayed} traces, ${report.totalSteps} steps, actions:`,
      report.actionCounts,
    );
  } finally {
    await Promise.all(drivers.map(d => d.cleanup()));
  }
});
