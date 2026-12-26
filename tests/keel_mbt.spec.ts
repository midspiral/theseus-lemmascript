import test from "node:test";
import assert from "node:assert/strict";
import { BroadcastChannel } from "node:worker_threads";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { runQuintMBT } from "../../lemmascript-quint/dist/connect.js";
import { Vessel } from "../src/runtime/vessel.ts";
import { BOOTSTRAP_AGENT_CAPS, createBootstrapBlueprint } from "../src/plugins/blueprints.ts";
import type {
  GenRecord,
  InFlightStep,
  InvocationRecord,
  SwapPhase,
} from "../src/kernel/keel.ts";
import type { GenerationBlueprint } from "../src/runtime/types.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const KEEL_SPEC_PATH = join(__dirname, "../specs/keel.qnt");
const EFFECTS_SPEC_PATH = join(__dirname, "../specs/effects.qnt");

interface ProjectedKeelState {
  gens: Map<number, GenRecord>;
  nextGenId: number;
  activeGenId: number;
  rollbackGenId: number;
  swap: SwapPhase;
  steps: InFlightStep[];
  invs: InvocationRecord[];
  nextStepId: number;
  logLen: number;
}

interface ProjectedEffectsState {
  gens: Map<number, GenRecord>;
  nextGenId: number;
  activeGenId: number;
  swap: SwapPhase;
  steps: InFlightStep[];
  nextStepId: number;
  invs: InvocationRecord[];
  nextInvokeId: number;
  lastEffectAllowed: boolean;
}

function decodeSwap(raw: unknown): SwapPhase {
  const obj = raw as { tag: string; value?: { candidateId: number; originInvokeId: number } };
  if (obj.tag === "Idle") return { tag: "idle" };
  if (obj.tag === "Staged") {
    return {
      tag: "staged",
      candidateId: Number(obj.value!.candidateId),
      originInvokeId: Number(obj.value!.originInvokeId),
    };
  }
  if (obj.tag === "Shadow") {
    return {
      tag: "shadow",
      candidateId: Number(obj.value!.candidateId),
      originInvokeId: Number(obj.value!.originInvokeId),
    };
  }
  throw new Error(`Unexpected SwapPhase variant: ${JSON.stringify(raw)}`);
}

function decodeGens(rawGens: Map<number, GenRecord>): Map<number, GenRecord> {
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
  return gens;
}

function decodeSteps(rawSteps: InFlightStep[]): InFlightStep[] {
  return rawSteps.map(s => ({
    stepId: Number(s.stepId),
    sessionId: Number(s.sessionId),
    genId: Number(s.genId),
    status: s.status,
  }));
}

function decodeInvs(rawInvs: InvocationRecord[]): InvocationRecord[] {
  return rawInvs.map(iv => ({
    invokeId: Number(iv.invokeId),
    parentId: Number(iv.parentId),
    stepId: Number(iv.stepId),
    genId: Number(iv.genId),
    mode: iv.mode,
    ancestors: new Set([...(iv.ancestors as Set<number>)].map(Number)),
    active: Boolean(iv.active),
    fenced: Boolean(iv.fenced),
  }));
}

function extractKeelSpecState(decoded: Record<string, unknown>): ProjectedKeelState {
  return {
    gens: decodeGens(decoded.gens as Map<number, GenRecord>),
    nextGenId: Number(decoded.nextGenId),
    activeGenId: Number(decoded.activeGenId),
    rollbackGenId: Number(decoded.rollbackGenId),
    swap: decodeSwap(decoded.swap),
    steps: decodeSteps(decoded.steps as InFlightStep[]),
    invs: decodeInvs(decoded.invs as InvocationRecord[]),
    nextStepId: Number(decoded.nextStepId),
    logLen: Number(decoded.logLen),
  };
}

function projectKeelVessel(vessel: Vessel): ProjectedKeelState {
  return {
    gens: vessel.getAllGenRecords(),
    nextGenId: vessel.getNextGenId(),
    activeGenId: vessel.getActiveGenId(),
    rollbackGenId: vessel.getRollbackGenId(),
    swap: vessel.getSwapPhase(),
    steps: vessel.getInFlightSteps().map(s => ({ ...s })),
    invs: vessel.getInvocations(),
    nextStepId: vessel.getNextStepId(),
    logLen: vessel.log.length,
  };
}

function extractEffectsSpecState(decoded: Record<string, unknown>): ProjectedEffectsState {
  return {
    gens: decodeGens(decoded.gens as Map<number, GenRecord>),
    nextGenId: Number(decoded.nextGenId),
    activeGenId: Number(decoded.activeGenId),
    swap: decodeSwap(decoded.swap),
    steps: decodeSteps(decoded.steps as InFlightStep[]),
    nextStepId: Number(decoded.nextStepId),
    invs: decodeInvs(decoded.invs as InvocationRecord[]),
    nextInvokeId: Number(decoded.nextInvokeId),
    lastEffectAllowed: Boolean(decoded.lastEffectAllowed),
  };
}

/**
 * Worker-side probe module for `specs/keel.qnt` real-worker MBT:
 * holds a real in-flight Worker invocation open across commits/rollbacks/aborts until
 * `finishStep` releases it (or `abortStep` delivers `cap.signal`).
 */
function buildHeldStepBlueprint(channelName: string): GenerationBlueprint {
  const source = `
    import { BroadcastChannel } from "node:worker_threads";
    const ch = new BroadcastChannel(${JSON.stringify(channelName)});
    const held = new Map();
    ch.onmessage = (ev) => {
      const msg = ev.data;
      if (msg.cmd === "release" && held.has(msg.stepId)) {
        const entry = held.get(msg.stepId);
        held.delete(msg.stepId);
        entry.resolve({ released: true, aborted: entry.signal.aborted });
      }
    };
    export async function holdStep(payload, cap) {
      const { stepId } = payload;
      const d = Promise.withResolvers();
      held.set(stepId, { resolve: d.resolve, signal: cap.signal });
      ch.postMessage({ kind: "entered", stepId, genId: cap.genId });
      return d.promise;
    }
  `;
  return {
    modules: [{ id: "held-step", version: 1, caps: [], source }],
    protocols: [{ id: "proto:hold", owner: "held-step", policy: "unique", requiredCap: "" }],
    contributions: [
      {
        id: "hold",
        protocolId: "proto:hold",
        owner: "held-step",
        priority: 1,
        target: { moduleId: "held-step", version: 1, exportName: "holdStep" },
      },
    ],
  };
}

/**
 * Worker-side adversarial nested-invocation harness for `specs/effects.qnt` MBT:
 * Runs inside real Node Worker Threads and supports:
 *  - holding arbitrary-depth nested invocations (`root -> child -> grandchild` and `shadowRoot -> shadowChild`)
 *  - spawning nested children directly via `parentCap.call("protocol.invoke", ...)`
 *  - settling any node early (modeling `Promise.race` returning while children remain alive)
 *  - retaining leaked `cap` references after settlement, abort, or candidate promotion and firing
 *    real `cap.call("cell.set", ...)` probes against the Vessel capability membrane!
 */
function buildEffectsProbeBlueprint(channelName: string): GenerationBlueprint {
  const source = `
    import { BroadcastChannel } from "node:worker_threads";
    const ch = new BroadcastChannel(${JSON.stringify(channelName)});
    const activeNodes = new Map();
    const leakedCaps = new Map();

    ch.onmessage = async (ev) => {
      const msg = ev.data;
      if (!msg || !msg.reqId) return;

      if (msg.cmd === "spawnChild" && activeNodes.has(msg.parentKey)) {
        const parent = activeNodes.get(msg.parentKey);
        // Fire nested protocol.invoke WITHOUT awaiting it on the parent's return path,
        // mirroring Promise.race / concurrent child tasks.
        const childPromise = parent.cap.call("protocol.invoke", {
          protocolId: "proto:probe",
          contribId: "probe",
          sessionId: 1,
          payload: { slotKey: msg.childKey },
        });
        childPromise.catch(() => {});
        ch.postMessage({ kind: "ack", reqId: msg.reqId, ok: true });
        return;
      }

      if (msg.cmd === "settleEarly" && activeNodes.has(msg.slotKey)) {
        const node = activeNodes.get(msg.slotKey);
        activeNodes.delete(msg.slotKey);
        node.resolve({ settledEarly: true });
        ch.postMessage({ kind: "ack", reqId: msg.reqId, ok: true });
        return;
      }

      if (msg.cmd === "probeCellSet" && leakedCaps.has(msg.slotKey)) {
        const cap = leakedCaps.get(msg.slotKey);
        try {
          await cap.call("cell.set", {
            sessionId: 1,
            cellName: "mbt_probe",
            value: msg.value,
          });
          ch.postMessage({ kind: "ack", reqId: msg.reqId, ok: true, isShadow: cap.isShadow });
        } catch (err) {
          ch.postMessage({
            kind: "ack",
            reqId: msg.reqId,
            ok: false,
            isShadow: cap.isShadow,
            error: err instanceof Error ? err.message : String(err),
          });
        }
        return;
      }
    };

    export async function holdNode(payload, cap) {
      const { slotKey } = payload;
      const d = Promise.withResolvers();
      activeNodes.set(slotKey, { cap, resolve: d.resolve });
      // Deliberately retain a reference to \`cap\` even after settlement / abort / promotion
      // so the MBT driver can adversarially fire \`cap.call("cell.set", ...)\` from any historical node.
      leakedCaps.set(slotKey, cap);
      ch.postMessage({ kind: "registered", slotKey, genId: cap.genId, isShadow: cap.isShadow });
      return d.promise;
    }
  `;
  return {
    modules: [
      {
        id: "effects-probe",
        version: 1,
        caps: ["cap:state-read", "cap:state-write", "cap:propose-gen"],
        source,
      },
    ],
    protocols: [
      { id: "proto:probe", owner: "effects-probe", policy: "unique", requiredCap: "" },
    ],
    contributions: [
      {
        id: "probe",
        protocolId: "proto:probe",
        owner: "effects-probe",
        priority: 1,
        target: { moduleId: "effects-probe", version: 1, exportName: "holdNode" },
      },
    ],
  };
}

let channelSeq = 0;

function createKeelVesselDriver(useWorkers: boolean) {
  let vessel!: Vessel;
  let channel: BroadcastChannel | undefined;
  let workerBp!: GenerationBlueprint;
  const enteredWaiters = new Map<number, () => void>();
  const enteredSteps = new Set<number>();
  const pendingTerminations = new Map<number, Promise<void>>();
  const bootstrap = createBootstrapBlueprint();

  function waitForEntered(stepId: number): Promise<void> {
    if (enteredSteps.has(stepId)) return Promise.resolve();
    return new Promise((resolve) => {
      enteredWaiters.set(stepId, resolve);
    });
  }

  return {
    async step(action: string, picks: Record<string, unknown>) {
      switch (action) {
        case "init": {
          await Promise.allSettled([...pendingTerminations.values()]);
          pendingTerminations.clear();
          enteredWaiters.clear();
          enteredSteps.clear();
          if (vessel) await vessel.shutdown();
          if (channel) {
            channel.close();
            channel = undefined;
          }
          if (useWorkers) {
            const chName = `theseus-keel-mbt-${++channelSeq}`;
            workerBp = buildHeldStepBlueprint(chName);
            channel = new BroadcastChannel(chName);
            channel.onmessage = (ev) => {
              const msg = ev.data as { kind?: string; stepId?: number };
              if (msg?.kind === "entered" && typeof msg.stepId === "number") {
                enteredSteps.add(msg.stepId);
                const w = enteredWaiters.get(msg.stepId);
                if (w) {
                  enteredWaiters.delete(msg.stepId);
                  w();
                }
              }
            };
          }
          vessel = new Vessel(useWorkers ? workerBp : bootstrap, {
            useWorkers,
            abortGraceMs: 60_000,
          });
          if (useWorkers) await vessel.boot();
          return;
        }
        case "stageGeneration": {
          const originInvokeId = Number(picks.originInvokeId);
          const hostBaseGenId = Number(picks.hostBaseGenId);
          const matchingInv = vessel.getInvocations().find(iv => iv.invokeId === originInvokeId);
          const baseGenId =
            originInvokeId < 0
              ? hostBaseGenId
              : matchingInv
                ? matchingInv.genId
                : vessel.getActiveGenId();
          const proposerCaps = picks.proposerCaps as Set<string>;
          const requestedCaps = picks.requestedCaps as Set<string>;
          const wellFormed = Boolean(picks.wellFormed);
          const candId = vessel.stageGeneration({
            baseGenId,
            originInvokeId,
            proposerCaps,
            requestedCapsUnion: requestedCaps,
            wellFormedOverride: wellFormed,
          });
          if (useWorkers) {
            const res = await vessel.workers.spawnGeneration(candId, workerBp, {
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
            const rootInvokeId = vessel.getStepRootInvokeId(step.stepId);
            assert.ok(rootInvokeId !== undefined);
            const entered = waitForEntered(step.stepId);
            const inv = vessel.workers.invoke(step.genId, {
              moduleId: "held-step",
              exportName: "holdStep",
              payload: { stepId: step.stepId },
              sessionId: step.sessionId,
              stepId: step.stepId,
              explicitInvokeId: rootInvokeId,
            });
            inv.promise.catch(() => {});
            await entered;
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
          if (useWorkers) {
            channel?.postMessage({ cmd: "release", stepId: step.stepId });
          }
          vessel.finishStep(step.stepId);
          return;
        }
        case "beginTerminateGeneration": {
          const gid = Number(picks.gid);
          vessel.beginTerminateGeneration(gid);
          if (useWorkers) {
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
      return projectKeelVessel(vessel);
    },
    async cleanup() {
      await Promise.allSettled([...pendingTerminations.values()]);
      pendingTerminations.clear();
      if (vessel) await vessel.shutdown();
      if (channel) {
        channel.close();
        channel = undefined;
      }
    },
  };
}

function createEffectsNestedWorkerDriver() {
  let vessel!: Vessel;
  let channel: BroadcastChannel | undefined;
  let probeBp!: GenerationBlueprint;
  let lastEffectAllowed = false;
  let reqSeq = 0;
  let writeSeq = 0;

  const registered = new Map<string, { genId: number; isShadow: boolean }>();
  const regWaiters = new Map<string, (info: { genId: number; isShadow: boolean }) => void>();
  const ackWaiters = new Map<number, (msg: Record<string, unknown>) => void>();
  const activePromises = new Map<number, Promise<unknown>>();

  function waitForRegistered(slotKey: string): Promise<{ genId: number; isShadow: boolean }> {
    const existing = registered.get(slotKey);
    if (existing) return Promise.resolve(existing);
    return new Promise((resolve) => {
      regWaiters.set(slotKey, resolve);
    });
  }

  function sendWorkerCmd(cmd: Record<string, unknown>): Promise<Record<string, unknown>> {
    const reqId = ++reqSeq;
    return new Promise((resolve) => {
      ackWaiters.set(reqId, resolve);
      channel!.postMessage({ ...cmd, reqId });
    });
  }

  return {
    async step(action: string, picks: Record<string, unknown>) {
      switch (action) {
        case "init": {
          registered.clear();
          regWaiters.clear();
          ackWaiters.clear();
          activePromises.clear();
          lastEffectAllowed = false;
          if (vessel) await vessel.shutdown();
          if (channel) {
            channel.close();
            channel = undefined;
          }
          const chName = `theseus-effects-mbt-${++channelSeq}`;
          probeBp = buildEffectsProbeBlueprint(chName);
          channel = new BroadcastChannel(chName);
          channel.onmessage = (ev) => {
            const msg = ev.data as Record<string, unknown>;
            if (msg?.kind === "registered" && typeof msg.slotKey === "string") {
              const info = { genId: Number(msg.genId), isShadow: Boolean(msg.isShadow) };
              registered.set(msg.slotKey, info);
              const w = regWaiters.get(msg.slotKey);
              if (w) {
                regWaiters.delete(msg.slotKey);
                w(info);
              }
            } else if (msg?.kind === "ack" && typeof msg.reqId === "number") {
              const w = ackWaiters.get(msg.reqId);
              if (w) {
                ackWaiters.delete(msg.reqId);
                w(msg);
              }
            }
          };

          vessel = new Vessel(probeBp, {
            useWorkers: true,
            retainInvocationHistory: true,
            // Long grace window keeps uncooperative fenced children alive inside the Worker
            // until explicitly settled, letting `attemptLiveEffect` adversarially probe them!
            abortGraceMs: 60_000,
          });
          await vessel.boot();
          return;
        }
        case "startRootStep": {
          const step = vessel.startStep(1);
          const rootInvokeId = vessel.getStepRootInvokeId(step.stepId)!;
          const slotKey = `inv-${rootInvokeId}`;
          const reg = waitForRegistered(slotKey);
          const inv = vessel.workers.invoke(step.genId, {
            moduleId: "effects-probe",
            exportName: "holdNode",
            payload: { slotKey },
            sessionId: 1,
            stepId: step.stepId,
            explicitInvokeId: rootInvokeId,
          });
          activePromises.set(rootInvokeId, inv.promise);
          inv.promise.catch(() => {});
          const info = await reg;
          assert.equal(info.isShadow, false, "Root live step invocation must see isShadow === false");
          return;
        }
        case "spawnChildInvocation": {
          const parentIdx = Number(picks.parentIdx);
          const parent = vessel.getInvocations()[parentIdx];
          assert.ok(parent, `Expected parent invocation at index ${parentIdx}`);
          const expectedChildId = vessel.getNextInvokeId();
          const parentKey = `inv-${parent.invokeId}`;
          const childKey = `inv-${expectedChildId}`;
          const reg = waitForRegistered(childKey);
          await sendWorkerCmd({ cmd: "spawnChild", parentKey, childKey });
          const info = await reg;
          const childRec = vessel.getInvocations().find(iv => iv.invokeId === expectedChildId);
          assert.ok(childRec, `Child invocation ${expectedChildId} must be registered in Vessel`);
          assert.equal(
            info.isShadow,
            childRec.mode === "shadow",
            `Real Worker child ${expectedChildId} cap.isShadow must match verified childEffectMode`,
          );
          return;
        }
        case "settleInvocationEarly": {
          const idx = Number(picks.idx);
          const target = vessel.getInvocations()[idx];
          assert.ok(target, `Expected invocation at index ${idx}`);
          const slotKey = `inv-${target.invokeId}`;
          await sendWorkerCmd({ cmd: "settleEarly", slotKey });
          // Wait until WorkerThreadRuntime receives the real Worker's `{ type: "result" }`
          // and runs `fenceInvocationSubtree` synchronously inside `settleInvocation`.
          const p = activePromises.get(target.invokeId);
          if (p) {
            await p;
            activePromises.delete(target.invokeId);
          } else {
            const deadline = Date.now() + 5000;
            while (Date.now() < deadline) {
              const cur = vessel.getInvocations()[idx];
              if (!cur.active) break;
              await new Promise(r => setTimeout(r, 2));
            }
          }
          assert.equal(
            vessel.getInvocations()[idx].active,
            false,
            `Invocation ${target.invokeId} must settle in Vessel after Worker returned early`,
          );
          return;
        }
        case "stageFromInvocation": {
          const originInvokeId = Number(picks.originInvokeId);
          const matching = vessel.getInvocations().find(iv => iv.invokeId === originInvokeId);
          const baseGenId = matching ? matching.genId : vessel.getActiveGenId();
          const candId = vessel.stageGeneration({
            proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
            baseGenId,
            originInvokeId,
            blueprint: probeBp,
          });
          const boot = await vessel.workers.spawnGeneration(candId, probeBp, { isShadow: true });
          assert.equal(boot.ok, true, `Shadow worker for candidate gen ${candId} must boot`);
          return;
        }
        case "beginShadow": {
          vessel.beginShadow(Number(picks.candId));
          return;
        }
        case "startShadowProbe": {
          const swap = vessel.getSwapPhase();
          assert.equal(swap.tag, "shadow");
          const shadowId = vessel.getNextInvokeId();
          const slotKey = `inv-${shadowId}`;
          const reg = waitForRegistered(slotKey);
          const inv = vessel.workers.invoke(swap.candidateId, {
            moduleId: "effects-probe",
            exportName: "holdNode",
            payload: { slotKey },
            sessionId: 1,
          });
          activePromises.set(shadowId, inv.promise);
          inv.promise.catch(() => {});
          const info = await reg;
          assert.equal(info.isShadow, true, "Shadow probe root must see cap.isShadow === true");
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
        case "attemptLiveEffect": {
          const idx = Number(picks.idx);
          const inv = vessel.getInvocations()[idx];
          assert.ok(inv, `Expected invocation at index ${idx}`);
          const token = `mbt-write-${++writeSeq}`;
          const expectedByKernel = vessel.canInvocationApplyLiveEffect(inv.invokeId);
          const reply = await sendWorkerCmd({
            cmd: "probeCellSet",
            slotKey: `inv-${inv.invokeId}`,
            value: token,
          });
          const liveVal = vessel.log.readCell(1, "mbt_probe");
          const didLiveWrite = liveVal === token;
          assert.equal(
            didLiveWrite,
            expectedByKernel,
            `Real Worker cell.set for inv ${inv.invokeId} (mode=${inv.mode}, active=${inv.active}, fenced=${inv.fenced}, reply=${JSON.stringify(reply)}) must match verified canApplyLiveEffect`,
          );
          lastEffectAllowed = didLiveWrite;
          return;
        }
        default:
          throw new Error(`Unhandled effects MBT action: ${action}`);
      }
    },
    getState(): ProjectedEffectsState {
      return {
        gens: vessel.getAllGenRecords(),
        nextGenId: vessel.getNextGenId(),
        activeGenId: vessel.getActiveGenId(),
        swap: vessel.getSwapPhase(),
        steps: vessel.getInFlightSteps().map(s => ({ ...s })),
        nextStepId: vessel.getNextStepId(),
        invs: vessel.getInvocations(),
        nextInvokeId: vessel.getNextInvokeId(),
        lastEffectAllowed,
      };
    },
    async cleanup() {
      if (vessel) await vessel.shutdown();
      if (channel) {
        channel.close();
        channel = undefined;
      }
    },
  };
}

const ALL_KEEL_ACTIONS = [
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

const ALL_EFFECTS_ACTIONS = [
  "startRootStep",
  "spawnChildInvocation",
  "settleInvocationEarly",
  "stageFromInvocation",
  "beginShadow",
  "startShadowProbe",
  "shadowPass",
  "commitGeneration",
  "abortSwap",
  "abortStep",
  "finishStep",
  "attemptLiveEffect",
];

test("Live Quint MBT against Vessel control plane (60 traces, all 11 actions incl. origin-bound swaps & split-phase reclaim)", async () => {
  const report = await runQuintMBT<ProjectedKeelState>({
    spec: KEEL_SPEC_PATH,
    main: "keel",
    invariant: "KeelSafety",
    nTraces: 60,
    maxSteps: 30,
    seed: "0x735e01",
    backend: "typescript",
    decode: { bigint: "number", sets: "set", maps: "map" },
    requiredActions: ALL_KEEL_ACTIONS,
    createDriver: () => createKeelVesselDriver(false),
    extractSpecState: extractKeelSpecState,
  });

  assert.equal(report.tracesReplayed, 60);
  assert.ok(report.totalSteps >= 500);
  console.log(
    `[MBT keel control-plane] ${report.tracesReplayed} traces, ${report.totalSteps} steps, actions:`,
    report.actionCounts,
  );
});

test("Live Quint MBT against real Node Worker Threads (16 traces, held in-flight Workers + overlapping async reclamation)", async () => {
  const drivers: Array<ReturnType<typeof createKeelVesselDriver>> = [];
  try {
    const report = await runQuintMBT<ProjectedKeelState>({
      spec: KEEL_SPEC_PATH,
      main: "keel",
      invariant: "KeelSafety",
      nTraces: 16,
      maxSteps: 22,
      seed: "0x735e02",
      backend: "typescript",
      decode: { bigint: "number", sets: "set", maps: "map" },
      createDriver: () => {
        const d = createKeelVesselDriver(true);
        drivers.push(d);
        return d;
      },
      extractSpecState: extractKeelSpecState,
    });
    assert.equal(report.tracesReplayed, 16);
    console.log(
      `[MBT keel real-workers] ${report.tracesReplayed} traces, ${report.totalSteps} steps, actions:`,
      report.actionCounts,
    );
  } finally {
    await Promise.all(drivers.map(d => d.cleanup()));
  }
});

test("Live Quint MBT for specs/effects.qnt against real nested Node Worker Threads (40 traces, all 12 actions incl. Promise.race, shadow children & adversarial cell.set probes)", async () => {
  const drivers: Array<ReturnType<typeof createEffectsNestedWorkerDriver>> = [];
  try {
    const report = await runQuintMBT<ProjectedEffectsState>({
      spec: EFFECTS_SPEC_PATH,
      main: "effects",
      invariant: "EffectsSafety",
      nTraces: 40,
      maxSteps: 18,
      seed: "0x735e03",
      backend: "typescript",
      decode: { bigint: "number", sets: "set", maps: "map" },
      requiredActions: ALL_EFFECTS_ACTIONS,
      createDriver: () => {
        const d = createEffectsNestedWorkerDriver();
        drivers.push(d);
        return d;
      },
      extractSpecState: extractEffectsSpecState,
    });
    assert.equal(report.tracesReplayed, 40);
    assert.ok(report.totalSteps >= 300);
    console.log(
      `[MBT effects nested-workers] ${report.tracesReplayed} traces, ${report.totalSteps} steps, actions:`,
      report.actionCounts,
    );
  } finally {
    await Promise.all(drivers.map(d => d.cleanup()));
  }
});
