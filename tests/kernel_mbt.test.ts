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
              ch.onmessage = (ev) => {
                if (ev.data?.release === payload.slotKey) finish(resolve, { genId: cap.genId });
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

function createLiveWorkerDriver() {
  let vessel: Vessel | null = null;
  let channel: BroadcastChannel | null = null;
  let bp!: Blueprint;
  const regWaiters = new Map<string, () => void>();
  const regDone = new Set<string>();
  const activeSteps = new Map<number, { abort: () => void; promise: Promise<unknown>; slotKey: string }>();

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

  return {
    async step(action: string, picks: Record<string, unknown>) {
      switch (action) {
        case "init": {
          if (vessel) await vessel.shutdown();
          if (channel) channel.close();
          regWaiters.clear();
          regDone.clear();
          activeSteps.clear();
          pendingEvolve = null;
          resetGates();

          const chName = `essence-mbt-${++channelSeq}`;
          bp = buildProbeBlueprint(chName);
          channel = new BroadcastChannel(chName);
          channel.onmessage = (ev) => {
            const msg = ev.data as { registered?: string };
            if (msg?.registered) {
              regDone.add(msg.registered);
              regWaiters.get(msg.registered)?.();
              regWaiters.delete(msg.registered);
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
          pendingEvolve = vessel!.evolve({
            proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
            blueprint: bp,
            baseGenId,
          });
          await preBootPromise;
          return;
        }

        case "passPreBoot":
          // Keep preBootGate paused until Quint explicitly chooses `beginShadow` or `abortSwap`.
          return;

        case "beginShadow": {
          assert.ok(preBootResolve, "Expected paused preBootGate before beginShadow");
          const resolve = preBootResolve;
          preBootResolve = null;
          resolve({ ok: true });
          await shadowPromise;
          return;
        }

        case "passShadow":
          // Keep shadowGate paused until Quint explicitly chooses `commitGeneration` or `abortSwap`.
          return;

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
          activeSteps.set(handle.step.stepId, { abort: handle.abort, promise: handle.promise, slotKey });
          return;
        }

        case "abortStep": {
          const sid = Number(picks.sid);
          activeSteps.get(sid)?.abort();
          return;
        }

        case "finishStep": {
          const sid = Number(picks.sid);
          const entry = activeSteps.get(sid);
          if (entry) {
            channel!.postMessage({ release: entry.slotKey });
            await entry.promise;
            activeSteps.delete(sid);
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
        case "attemptLiveEffect":
          return;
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

test("Live Quint MBT: real Node 24 Worker Vessel conforms to specs/kernel.qnt across 40 traces", async () => {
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
    console.log(
      `[MBT essence live-workers] ${report.tracesReplayed} traces, ${report.totalSteps} steps, actions:`,
      report.actionCounts,
    );
  } finally {
    await Promise.all(drivers.map(d => d.cleanup()));
  }
});
