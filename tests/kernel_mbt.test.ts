import assert from "node:assert/strict";
import { dirname, join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { BroadcastChannel } from "node:worker_threads";

import { runQuintMBT } from "../../lemmascript-quint/dist/connect.js";
import type { SwapPhase } from "../src/kernel.ts";
import { EVOLVE_CAP, type Blueprint, type GateResult } from "../src/types.ts";
import { Vessel } from "../src/vessel.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const SPEC_PATH = join(__dirname, "../specs/kernel.qnt");

interface ProjectedState {
  activeGenId: number;
  rollbackGenId: number;
  swapTag: SwapPhase["tag"];
  liveWorkerGens: number[];
}

function decodeSwap(raw: unknown): SwapPhase {
  const o = raw as { tag: string; value?: { candidateId: number; originInvokeId: number } };
  if (o.tag === "Idle") return { tag: "idle" };
  if (o.tag === "Staged") {
    return { tag: "staged", candidateId: Number(o.value!.candidateId), originInvokeId: Number(o.value!.originInvokeId) };
  }
  return { tag: "shadow", candidateId: Number(o.value!.candidateId), originInvokeId: Number(o.value!.originInvokeId) };
}

function extractSpecState(s: Record<string, unknown>): ProjectedState {
  const swap = decodeSwap(s.swap);
  const rawGens = s.gens as Map<number, Record<string, unknown>>;
  const liveWorkerGens: number[] = [];
  for (const [k, v] of rawGens.entries()) {
    const gid = Number(k);
    const committed = Boolean(v.committed);
    const reclaiming = Boolean(v.reclaiming);
    const terminated = Boolean(v.terminated);
    const isActiveShadow = swap.tag === "shadow" && swap.candidateId === gid;
    if ((committed || isActiveShadow) && !reclaiming && !terminated) {
      liveWorkerGens.push(gid);
    }
  }
  liveWorkerGens.sort((a, b) => a - b);
  return {
    activeGenId: Number(s.activeGenId),
    rollbackGenId: Number(s.rollbackGenId),
    swapTag: swap.tag,
    liveWorkerGens,
  };
}

let channelSeq = 0;

function buildProbeBlueprint(channelName: string): Blueprint {
  return {
    modules: [
      {
        id: "probe",
        caps: ["cap:state-read", "cap:state-write", EVOLVE_CAP],
        source: `
          import { BroadcastChannel } from "node:worker_threads";
          export async function hold(payload, cap) {
            const ch = new BroadcastChannel(${JSON.stringify(channelName)});
            return await new Promise((resolve, reject) => {
              const finish = (fn, arg) => { ch.close(); fn(arg); };
              ch.onmessage = async (ev) => {
                if (ev.data?.release === payload.slotKey) {
                  finish(resolve, { genId: cap.genId });
                } else if (ev.data?.writeCell === payload.slotKey) {
                  let ok = false;
                  try {
                    await cap.call("cell.set", { sessionId: cap.sessionId, name: "mbt-probe", value: ev.data.val });
                    ok = true;
                  } catch {
                    ok = false;
                  }
                  ch.postMessage({ ackWrite: ev.data.reqId, ok });
                }
              };
              cap.signal.addEventListener("abort", () => finish(reject, new Error("aborted")), { once: true });
              ch.postMessage({ registered: payload.slotKey, genId: cap.genId });
            });
          }
          export async function ping(_p, cap) { return { genId: cap.genId, shadow: cap.shadow }; }
        `,
      },
    ],
    protocols: [],
    contributions: [],
  };
}

interface ActiveSlot {
  stepId: number;
  invokeId: number;
  specInvId: number;
  genId: number;
  aborting: boolean;
  abort: () => void;
  promise: Promise<unknown>;
  slotKey: string;
}

function createLiveWorkerDriver() {
  let vessel: Vessel | null = null;
  let channel: BroadcastChannel | null = null;
  let bp!: Blueprint;
  let nextSpecInvId = 1;
  let nextReqId = 1;
  let liveEffectChecks = 0;

  const regWaiters = new Map<string, () => void>();
  const regDone = new Set<string>();
  const writeWaiters = new Map<number, (ok: boolean) => void>();
  const activeSteps = new Map<number, ActiveSlot>();
  // Tracks active spec invokeId -> { implInvokeId, slot? } in Quint's `invs` list order
  const specInvs: Array<{ specInvId: number; implInvokeId: number; stepId: number; genId: number; shadow: boolean }> = [];

  let pendingEvolve: Promise<unknown> | null = null;
  let preBootEntered: (() => void) | null = null;
  let preBootResolve: ((r: GateResult) => void) | null = null;
  let shadowEntered: (() => void) | null = null;
  let shadowResolve: ((r: GateResult) => void) | null = null;
  let preBootPromise: Promise<void> | null = null;
  let shadowPromise: Promise<void> | null = null;

  const waitReg = (slotKey: string) =>
    regDone.has(slotKey)
      ? Promise.resolve()
      : new Promise<void>(r => { regWaiters.set(slotKey, r); });

  const resetGates = () => {
    preBootPromise = new Promise<void>(r => { preBootEntered = r; });
    shadowPromise = new Promise<void>(r => { shadowEntered = r; });
    preBootResolve = null;
    shadowResolve = null;
  };

  const removeSpecInvsBy = (pred: (x: (typeof specInvs)[number]) => boolean) => {
    for (let i = specInvs.length - 1; i >= 0; i--) {
      if (pred(specInvs[i])) specInvs.splice(i, 1);
    }
  };

  return {
    getLiveEffectChecks: () => liveEffectChecks,

    async step(action: string, picks: Record<string, unknown>) {
      switch (action) {
        case "init": {
          if (vessel) await vessel.shutdown();
          if (channel) channel.close();
          regWaiters.clear();
          regDone.clear();
          writeWaiters.clear();
          activeSteps.clear();
          specInvs.length = 0;
          nextSpecInvId = 1;
          pendingEvolve = null;
          resetGates();

          const chName = `theseus-mbt-${++channelSeq}`;
          bp = buildProbeBlueprint(chName);
          channel = new BroadcastChannel(chName);
          channel.onmessage = (ev) => {
            const msg = ev.data as { registered?: string; ackWrite?: number; ok?: boolean };
            if (msg?.registered) {
              regDone.add(msg.registered);
              regWaiters.get(msg.registered)?.();
              regWaiters.delete(msg.registered);
            } else if (typeof msg?.ackWrite === "number") {
              writeWaiters.get(msg.ackWrite)?.(Boolean(msg.ok));
              writeWaiters.delete(msg.ackWrite);
            }
          };

          vessel = new Vessel(bp, {
            autoReclaim: false,
            preBootGate: async (_v, _b, meta) => {
              if (meta.isBootstrap) return { ok: true };
              return await new Promise<GateResult>((resolve) => {
                preBootResolve = resolve;
                preBootEntered?.();
              });
            },
            shadowGate: async (v, candId) => {
              const res = await v.invokeInGen(candId, 9, { moduleId: "probe", exportName: "ping" }, {});
              if (!res.ok) return { ok: false, error: res.error };
              return await new Promise<GateResult>((resolve) => {
                shadowResolve = resolve;
                shadowEntered?.();
              });
            },
          });
          await vessel.boot();
          return;
        }

        case "stageGeneration": {
          resetGates();
          const baseGenId = Number(picks.baseId ?? vessel!.getActiveGenId());
          const specOriginId = Number(picks.originId ?? -1);
          const mappedOrigin =
            specOriginId >= 0
              ? specInvs.find(x => x.specInvId === specOriginId)?.implInvokeId
              : -1;
          pendingEvolve = vessel!.evolve({
            proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
            blueprint: bp,
            baseGenId,
            ...(mappedOrigin !== undefined && mappedOrigin >= 0 ? { originInvokeId: mappedOrigin } : {}),
          });
          await preBootPromise;
          return;
        }

        case "passPreBoot":
          return;

        case "beginShadow": {
          assert.ok(preBootResolve, "Expected paused preBootGate before beginShadow");
          const candId = vessel!.getSwapPhase().tag === "staged"
            ? (vessel!.getSwapPhase() as { tag: "staged"; candidateId: number }).candidateId
            : -1;
          const resolve = preBootResolve;
          preBootResolve = null;
          resolve({ ok: true });
          await shadowPromise;
          specInvs.push({
            specInvId: nextSpecInvId++,
            implInvokeId: -1,
            stepId: -1,
            genId: candId,
            shadow: true,
          });
          return;
        }

        case "passShadow": {
          const sw = vessel!.getSwapPhase();
          if (sw.tag === "shadow") removeSpecInvsBy(x => x.genId === sw.candidateId);
          return;
        }

        case "commitGeneration": {
          assert.ok(shadowResolve && pendingEvolve, "Expected paused shadowGate before commit");
          const resolve = shadowResolve;
          shadowResolve = null;
          resolve({ ok: true });
          await pendingEvolve;
          pendingEvolve = null;
          return;
        }

        case "abortSwap": {
          const sw = vessel!.getSwapPhase();
          if (sw.tag !== "idle") removeSpecInvsBy(x => x.genId === sw.candidateId);
          if (preBootResolve) {
            const r = preBootResolve;
            preBootResolve = null;
            r({ ok: false, error: "aborted in preBootGate" });
          } else if (shadowResolve) {
            const r = shadowResolve;
            shadowResolve = null;
            r({ ok: false, error: "aborted in shadowGate" });
          }
          if (pendingEvolve) {
            await pendingEvolve;
            pendingEvolve = null;
          }
          return;
        }

        case "startStep": {
          const sess = Number(picks.sess);
          const slotKey = `step-${sess}-${Date.now()}-${Math.random()}`;
          const reg = waitReg(slotKey);
          const handle = vessel!.runStep(sess, { moduleId: "probe", exportName: "hold" }, { slotKey });
          handle.promise.catch(() => {});
          await reg;
          const specInvId = nextSpecInvId++;
          activeSteps.set(handle.step.stepId, {
            stepId: handle.step.stepId,
            invokeId: handle.invokeId,
            specInvId,
            genId: handle.step.genId,
            aborting: false,
            abort: handle.abort,
            promise: handle.promise,
            slotKey,
          });
          specInvs.push({
            specInvId,
            implInvokeId: handle.invokeId,
            stepId: handle.step.stepId,
            genId: handle.step.genId,
            shadow: false,
          });
          return;
        }

        case "abortStep": {
          const sid = Number(picks.sid);
          const slot = activeSteps.get(sid);
          if (slot) {
            slot.aborting = true;
            slot.abort();
          }
          return;
        }

        case "finishStep": {
          const sid = Number(picks.sid);
          const entry = activeSteps.get(sid);
          if (entry) {
            channel!.postMessage({ release: entry.slotKey });
            await entry.promise;
            activeSteps.delete(sid);
            removeSpecInvsBy(x => x.stepId === sid);
          }
          return;
        }

        case "rollbackGeneration": {
          vessel!.rollback();
          return;
        }

        case "beginReclaim": {
          await vessel!.reclaimGeneration(Number(picks.gid));
          return;
        }

        case "finishReclaim":
          return;

        case "attemptLiveEffect": {
          // Exercise a real `cell.set` probe from the chosen live Worker step when non-aborting!
          const idx = Number(picks.idx);
          const target = specInvs[idx];
          if (target && !target.shadow && target.stepId >= 0) {
            const slot = activeSteps.get(target.stepId);
            if (slot && !slot.aborting) {
              const reqId = nextReqId++;
              const ack = new Promise<boolean>(r => { writeWaiters.set(reqId, r); });
              channel!.postMessage({ writeCell: slot.slotKey, reqId, val: reqId });
              const ok = await ack;
              assert.equal(ok, true, "Authorized live Worker step cell.set must succeed");
              liveEffectChecks++;
            }
          }
          return;
        }
      }
    },

    async getState(): Promise<ProjectedState> {
      const liveWorkerGens: number[] = [];
      for (let gid = 0; gid <= 6; gid++) {
        if (vessel!.isWorkerAlive(gid)) liveWorkerGens.push(gid);
      }
      return {
        activeGenId: vessel!.getActiveGenId(),
        rollbackGenId: vessel!.getRollbackGenId(),
        swapTag: vessel!.getSwapPhase().tag,
        liveWorkerGens,
      };
    },

    async cleanup() {
      if (preBootResolve) preBootResolve({ ok: false, error: "cleanup" });
      if (shadowResolve) shadowResolve({ ok: false, error: "cleanup" });
      if (vessel) await vessel.shutdown();
      if (channel) channel.close();
    },
  };
}

test("Live Quint MBT: real Node 24 Worker Vessel conforms to specs/kernel.qnt across 40 traces (incl. origin-bound swaps & live cell.set)", async () => {
  const drivers: Array<ReturnType<typeof createLiveWorkerDriver>> = [];
  try {
    const report = await runQuintMBT<ProjectedState>({
      spec: SPEC_PATH,
      main: "kernel",
      invariant: "Safety",
      nTraces: 40,
      maxSteps: 24,
      seed: "0x735e22",
      backend: "typescript",
      decode: { bigint: "number", sets: "set", maps: "map" },
      requiredActions: [
        "stageGeneration",
        "passPreBoot",
        "beginShadow",
        "passShadow",
        "commitGeneration",
        "abortSwap",
        "startStep",
        "abortStep",
        "finishStep",
        "rollbackGeneration",
        "beginReclaim",
        "attemptLiveEffect",
      ],
      createDriver: () => {
        const d = createLiveWorkerDriver();
        drivers.push(d);
        return d;
      },
      extractSpecState,
    });
    assert.equal(report.tracesReplayed, 40);
    assert.ok(report.totalSteps >= 400);
    const totalLiveEffects = drivers.reduce((acc, d) => acc + d.getLiveEffectChecks(), 0);
    assert.ok(totalLiveEffects > 0, "Expected live Worker cell.set probes to execute during MBT");
    console.log(
      `[MBT live-workers] ${report.tracesReplayed} traces, ${report.totalSteps} steps, ${totalLiveEffects} live cell.set probes, actions:`,
      report.actionCounts,
    );
  } finally {
    await Promise.all(drivers.map(d => d.cleanup()));
  }
});
