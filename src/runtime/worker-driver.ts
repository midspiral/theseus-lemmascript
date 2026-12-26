import { Worker } from "node:worker_threads";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";
import type {
  GenerationBlueprint,
  HostCapCall,
  HostCapReply,
  SymbolicCallOutcome,
  WorkerToHostMsg,
} from "./types.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const WORKER_ENTRY = join(__dirname, "worker-entry.mjs");

export interface ActiveInvocation<T = unknown> {
  invokeId: number;
  genId: number;
  abort(): void;
  promise: Promise<SymbolicCallOutcome<T>>;
}

export type HostCapHandler = (
  genId: number,
  isShadow: boolean,
  req: HostCapCall,
) => Promise<HostCapReply>;

interface WorkerSlot {
  genId: number;
  isShadow: boolean;
  worker: Worker;
  terminated: boolean;
  pending: Map<
    number,
    {
      resolve: (outcome: SymbolicCallOutcome<unknown>) => void;
      timer?: NodeJS.Timeout;
    }
  >;
}

/**
 * Layer 4 execution boundary: runs each generation inside its own isolated
 * Node Worker Thread (separate V8 isolate & heap) with zero shared closures.
 * Terminating a generation hard-kills its Worker via `worker.terminate()`,
 * reclaiming leaked timers, infinite loops, and memory by construction.
 */
export class WorkerThreadRuntime {
  private slots = new Map<number, WorkerSlot>();
  private nextInvokeId = 1;
  private capHandler: HostCapHandler;

  constructor(capHandler: HostCapHandler) {
    this.capHandler = capHandler;
  }

  /** Spawn an isolated Worker Thread for `genId` and boot its module bundles. */
  async spawnGeneration(
    genId: number,
    blueprint: GenerationBlueprint,
    options: { isShadow: boolean; bootTimeoutMs?: number },
  ): Promise<{ ok: true } | { ok: false; error: string }> {
    const bootTimeoutMs = options.bootTimeoutMs ?? 5000;
    const worker = new Worker(WORKER_ENTRY, {
      workerData: {
        genId,
        isShadow: options.isShadow,
        modules: blueprint.modules.map(m => ({
          id: m.id,
          version: m.version,
          filePath: m.filePath,
          source: m.source,
        })),
      },
    });

    const slot: WorkerSlot = {
      genId,
      isShadow: options.isShadow,
      worker,
      terminated: false,
      pending: new Map(),
    };
    this.slots.set(genId, slot);

    const bootPromise = new Promise<{ ok: true } | { ok: false; error: string }>((resolve) => {
      let settled = false;
      const done = (res: { ok: true } | { ok: false; error: string }) => {
        if (settled) return;
        settled = true;
        clearTimeout(timer);
        resolve(res);
      };

      const timer = setTimeout(() => {
        void this.terminateGeneration(genId);
        done({ ok: false, error: `Generation ${genId} boot timed out after ${bootTimeoutMs}ms` });
      }, bootTimeoutMs);

      worker.on("message", (msg: WorkerToHostMsg) => {
        if (msg.type === "ready") {
          if (msg.ok) {
            done({ ok: true });
          } else {
            void this.terminateGeneration(genId);
            done({ ok: false, error: msg.error ?? "Worker failed to boot" });
          }
          return;
        }
        if (msg.type === "cap_req") {
          void this.capHandler(genId, slot.isShadow, msg.req)
            .then((res) => {
              if (!slot.terminated) {
                worker.postMessage({ type: "cap_res", res });
              }
            })
            .catch((err) => {
              if (!slot.terminated) {
                worker.postMessage({
                  type: "cap_res",
                  res: {
                    callId: msg.req.callId,
                    ok: false,
                    error: err instanceof Error ? err.message : String(err),
                  },
                });
              }
            });
          return;
        }
        if (msg.type === "result") {
          const entry = slot.pending.get(msg.invokeId);
          if (!entry) return;
          slot.pending.delete(msg.invokeId);
          if (entry.timer) clearTimeout(entry.timer);
          if (msg.ok) {
            entry.resolve({ ok: true, value: msg.value });
          } else {
            entry.resolve({
              ok: false,
              error: msg.error ?? "Invocation failed",
              aborted: msg.aborted,
            });
          }
        }
      });

      worker.on("error", (err: unknown) => {
        const msg = err instanceof Error ? err.message : String(err);
        done({ ok: false, error: msg });
        this.failAllPending(slot, msg);
      });

      worker.on("exit", (code) => {
        slot.terminated = true;
        if (!settled) {
          done({ ok: false, error: `Worker exited during boot with code ${code}` });
        }
        this.failAllPending(slot, `Worker for generation ${genId} terminated (code ${code})`);
      });
    });

    return bootPromise;
  }

  /** Promote a live shadow worker to serving live traffic (flips isShadow flag in host capability gate). */
  promoteToLive(genId: number): void {
    const slot = this.slots.get(genId);
    if (!slot || slot.terminated) {
      throw new Error(`Cannot promote missing or terminated worker for generation ${genId}`);
    }
    slot.isShadow = false;
  }

  isAlive(genId: number): boolean {
    const slot = this.slots.get(genId);
    return !!slot && !slot.terminated;
  }

  /** Invoke a symbolic export `{ moduleId, exportName }` inside `genId`'s Worker Thread. */
  invoke<T = unknown>(
    genId: number,
    params: {
      moduleId: string;
      exportName: string;
      payload: unknown;
      sessionId: number;
      timeoutMs?: number;
    },
  ): ActiveInvocation<T> {
    const slot = this.slots.get(genId);
    const invokeId = this.nextInvokeId++;
    if (!slot || slot.terminated) {
      return {
        invokeId,
        genId,
        abort() {},
        promise: Promise.resolve({
          ok: false,
          error: `Generation ${genId} worker is not alive`,
        }),
      };
    }

    const promise = new Promise<SymbolicCallOutcome<T>>((resolve) => {
      let timer: NodeJS.Timeout | undefined;
      if (params.timeoutMs && params.timeoutMs > 0) {
        timer = setTimeout(() => {
          const entry = slot.pending.get(invokeId);
          if (!entry) return;
          slot.pending.delete(invokeId);
          // Hard timeout: cooperative abort first; caller may terminate shadow worker on hang.
          if (!slot.terminated) {
            slot.worker.postMessage({ type: "abort", invokeId });
          }
          resolve({
            ok: false,
            aborted: true,
            error: `Invocation timed out after ${params.timeoutMs}ms`,
          });
        }, params.timeoutMs);
      }

      slot.pending.set(invokeId, {
        resolve: resolve as (o: SymbolicCallOutcome<unknown>) => void,
        timer,
      });

      slot.worker.postMessage({
        type: "invoke",
        invokeId,
        moduleId: params.moduleId,
        exportName: params.exportName,
        payload: params.payload,
        sessionId: params.sessionId,
        genId,
        isShadow: slot.isShadow,
      });
    });

    return {
      invokeId,
      genId,
      abort: () => {
        if (!slot.terminated) {
          slot.worker.postMessage({ type: "abort", invokeId });
        }
      },
      promise,
    };
  }

  /** Hard-reclaim `genId`'s Worker Thread isolate (kills leaked timers, infinite loops, heap). */
  async terminateGeneration(genId: number): Promise<void> {
    const slot = this.slots.get(genId);
    if (!slot || slot.terminated) return;
    slot.terminated = true;
    this.failAllPending(slot, `Generation ${genId} terminated`);
    try {
      await slot.worker.terminate();
    } catch {
      // Worker may already be exiting
    }
  }

  async terminateAll(): Promise<void> {
    const ids = [...this.slots.keys()];
    await Promise.all(ids.map(id => this.terminateGeneration(id)));
    this.slots.clear();
  }

  private failAllPending(slot: WorkerSlot, reason: string): void {
    for (const [id, entry] of slot.pending.entries()) {
      slot.pending.delete(id);
      if (entry.timer) clearTimeout(entry.timer);
      entry.resolve({ ok: false, error: reason, aborted: true });
    }
  }
}
