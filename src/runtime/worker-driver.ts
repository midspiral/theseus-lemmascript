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

export const DEFAULT_ABORT_GRACE_MS = 300;

export interface ActiveInvocation<T = unknown> {
  invokeId: number;
  genId: number;
  abort(reason?: string): void;
  promise: Promise<SymbolicCallOutcome<T>>;
}

export interface HostCapContext {
  genId: number;
  isShadow: boolean;
  invokeId: number;
  signal: AbortSignal;
}

export type HostCapHandler = (
  ctx: HostCapContext,
  req: HostCapCall,
) => Promise<HostCapReply>;

interface PendingInvocation {
  invokeId: number;
  genId: number;
  /** Frozen shadow mode captured when this invocation was created (never mutated on promotion). */
  isShadow: boolean;
  parentInvokeId?: number;
  children: Set<number>;
  fenced: boolean;
  settled: boolean;
  abortReason: string;
  hostAbort: AbortController;
  resolve: (outcome: SymbolicCallOutcome<unknown>) => void;
  timeoutTimer?: NodeJS.Timeout;
  graceTimer?: NodeJS.Timeout;
  abortGraceMs: number;
}

interface WorkerSlot {
  genId: number;
  isShadow: boolean;
  worker: Worker;
  terminated: boolean;
  pending: Map<number, PendingInvocation>;
  /** Permanently records every fenced/cancelled invokeId on this Worker so late cap_reqs are rejected. */
  fencedInvokes: Set<number>;
}

/**
 * Layer 4 execution boundary: runs each generation inside its own isolated
 * Node Worker Thread (separate V8 isolate & heap) with zero shared closures.
 *
 * Cancellation & fencing guarantees (runtime shell):
 * - Explicit `abort()` and `timeoutMs` both invoke the same `cancelInvocationTree()` path:
 *   the invocation and all nested descendant invocations are fenced IMMEDIATELY (host effects
 *   are rejected before the grace window starts), their host `AbortSignal`s fire synchronously
 *   (so in-flight async host ops like `evolve.propose` abort before commit), and `{ type: "abort" }`
 *   is posted to every Worker in the tree.
 * - If an uncooperative Worker ignores `cap.signal`, the invocation force-settles as aborted
 *   after `abortGraceMs` (default 300ms). Forced settlement revokes host-effect access via fencing,
 *   while the underlying JS computation may persist in the Worker isolate until generation
 *   reclamation calls `worker.terminate()`.
 */
export class WorkerThreadRuntime {
  private slots = new Map<number, WorkerSlot>();
  private invocations = new Map<number, PendingInvocation>();
  private nextInvokeId = 1;
  private capHandler: HostCapHandler;
  private readonly defaultAbortGraceMs: number;

  constructor(capHandler: HostCapHandler, options: { abortGraceMs?: number } = {}) {
    this.capHandler = capHandler;
    this.defaultAbortGraceMs = options.abortGraceMs ?? DEFAULT_ABORT_GRACE_MS;
  }

  /** Spawn an isolated Worker Thread for `genId`, boot modules, and verify contribution exports. */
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
        requiredExports: blueprint.contributions.map(c => ({
          contribId: c.id,
          protocolId: c.protocolId,
          moduleId: c.target.moduleId,
          exportName: c.target.exportName,
        })),
      },
    });

    const slot: WorkerSlot = {
      genId,
      isShadow: options.isShadow,
      worker,
      terminated: false,
      pending: new Map(),
      fencedInvokes: new Set(),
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
          const invokeId = msg.req.invokeId;
          const inv = slot.pending.get(invokeId);
          // Immediate fence check: reject any cap_req from a fenced, cancelled, or unknown invocation.
          if (!inv || inv.fenced || inv.settled || slot.fencedInvokes.has(invokeId)) {
            if (!slot.terminated) {
              worker.postMessage({
                type: "cap_res",
                res: {
                  callId: msg.req.callId,
                  ok: false,
                  error: "Capability denied: invocation is aborted/fenced",
                },
              });
            }
            return;
          }

          void this.capHandler(
            {
              genId,
              // Use the invocation's frozen `isShadow` (never live `slot.isShadow`) so a child
              // started during shadow mode can never gain live-mode host access after promotion.
              isShadow: inv.isShadow,
              invokeId,
              signal: inv.hostAbort.signal,
            },
            msg.req,
          )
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
          if (!entry || entry.settled) return;
          if (entry.fenced) {
            this.settleInvocation(entry, {
              ok: false,
              aborted: true,
              error: entry.abortReason,
            });
            return;
          }
          if (msg.ok) {
            this.settleInvocation(entry, { ok: true, value: msg.value });
          } else {
            this.settleInvocation(entry, {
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

  /**
   * Promote a live shadow worker to serving live traffic.
   * Immediately fences & cancels any remaining shadow-mode invocations before flipping
   * `slot.isShadow = false` so no shadow task can outlive shadow verification into live mode.
   */
  promoteToLive(genId: number): void {
    const slot = this.slots.get(genId);
    if (!slot || slot.terminated) {
      throw new Error(`Cannot promote missing or terminated worker for generation ${genId}`);
    }
    this.cancelGenerationInvocations(genId, "Shadow phase ended");
    slot.isShadow = false;
  }

  isAlive(genId: number): boolean {
    const slot = this.slots.get(genId);
    return !!slot && !slot.terminated;
  }

  isInvocationFenced(invokeId: number): boolean {
    const inv = this.invocations.get(invokeId);
    if (inv) return inv.fenced;
    for (const slot of this.slots.values()) {
      if (slot.fencedInvokes.has(invokeId)) return true;
    }
    return false;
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
      parentInvokeId?: number;
      abortGraceMs?: number;
    },
  ): ActiveInvocation<T> {
    const slot = this.slots.get(genId);
    const invokeId = this.nextInvokeId++;
    const abortGraceMs = params.abortGraceMs ?? this.defaultAbortGraceMs;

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

    // If the parent invocation is ALREADY fenced/aborted, refuse to spawn a child invocation!
    if (params.parentInvokeId !== undefined) {
      const parent = this.invocations.get(params.parentInvokeId);
      if (!parent || parent.fenced || parent.settled) {
        slot.fencedInvokes.add(invokeId);
        return {
          invokeId,
          genId,
          abort() {},
          promise: Promise.resolve({
            ok: false,
            aborted: true,
            error: "Parent invocation is already aborted/fenced",
          }),
        };
      }
    }

    let entry!: PendingInvocation;
    const promise = new Promise<SymbolicCallOutcome<T>>((resolve) => {
      const parentEntry =
        params.parentInvokeId !== undefined ? this.invocations.get(params.parentInvokeId) : undefined;
      // Freeze shadow mode at creation time; children of a shadow invocation stay shadow forever.
      const invokeIsShadow = slot.isShadow || Boolean(parentEntry?.isShadow);
      entry = {
        invokeId,
        genId,
        isShadow: invokeIsShadow,
        parentInvokeId: params.parentInvokeId,
        children: new Set(),
        fenced: false,
        settled: false,
        abortReason: "Step aborted",
        hostAbort: new AbortController(),
        resolve: resolve as (o: SymbolicCallOutcome<unknown>) => void,
        abortGraceMs,
      };

      if (parentEntry) {
        parentEntry.children.add(invokeId);
      }

      if (params.timeoutMs && params.timeoutMs > 0) {
        entry.timeoutTimer = setTimeout(() => {
          this.cancelInvocationTree(invokeId, `Invocation timed out after ${params.timeoutMs}ms`);
        }, params.timeoutMs);
      }

      slot.pending.set(invokeId, entry);
      this.invocations.set(invokeId, entry);

      slot.worker.postMessage({
        type: "invoke",
        invokeId,
        moduleId: params.moduleId,
        exportName: params.exportName,
        payload: params.payload,
        sessionId: params.sessionId,
        genId,
        isShadow: invokeIsShadow,
      });
    });

    return {
      invokeId,
      genId,
      abort: (reason = "Step aborted") => {
        this.cancelInvocationTree(invokeId, reason);
      },
      promise,
    };
  }

  /**
   * Unified cancellation path for BOTH explicit aborts and timeouts:
   *  1. Immediately fences `invokeId` and every nested descendant invocation so no host effects
   *     can execute during the cleanup grace window.
   *  2. Fires every descendant's host `AbortSignal` synchronously (cancelling in-flight async
   *     host operations such as `evolve.propose`).
   *  3. Posts `{ type: "abort" }` to every Worker in the tree for cooperative cleanup.
   *  4. Starts a grace timer (`abortGraceMs`, default 300ms) to force-settle uncooperative hangs.
   */
  cancelInvocationTree(invokeId: number, reason = "Step aborted"): void {
    const entry = this.invocations.get(invokeId);
    if (!entry || entry.settled) return;

    const alreadyFenced = entry.fenced;
    entry.fenced = true;
    entry.abortReason = reason;
    if (entry.timeoutTimer) {
      clearTimeout(entry.timeoutTimer);
      entry.timeoutTimer = undefined;
    }

    const slot = this.slots.get(entry.genId);
    if (slot) {
      slot.fencedInvokes.add(invokeId);
    }

    // Recurse immediately over all nested child invocations before awaiting anything.
    for (const childId of [...entry.children]) {
      this.cancelInvocationTree(childId, reason);
    }

    if (!entry.hostAbort.signal.aborted) {
      entry.hostAbort.abort(new Error(reason));
    }

    if (!alreadyFenced) {
      if (slot && !slot.terminated) {
        slot.worker.postMessage({ type: "abort", invokeId });
      }
      if (!entry.settled && !entry.graceTimer) {
        entry.graceTimer = setTimeout(() => {
          if (!entry.settled) {
            this.settleInvocation(entry, {
              ok: false,
              aborted: true,
              error: entry.abortReason,
            });
          }
        }, entry.abortGraceMs);
      }
    }
  }

  private settleInvocation(entry: PendingInvocation, outcome: SymbolicCallOutcome<unknown>): void {
    if (entry.settled) return;
    entry.settled = true;
    if (entry.timeoutTimer) {
      clearTimeout(entry.timeoutTimer);
      entry.timeoutTimer = undefined;
    }
    if (entry.graceTimer) {
      clearTimeout(entry.graceTimer);
      entry.graceTimer = undefined;
    }
    const slot = this.slots.get(entry.genId);
    // Structured concurrency: when a parent invocation settles (including early exit via Promise.race),
    // immediately fence and cancel all outstanding descendant invocations so no orphan child can outlive
    // its parent, survive cancellation/timeout, or leak shadow work past promotion.
    const childReason = entry.fenced ? entry.abortReason : "Parent invocation ended";
    for (const childId of [...entry.children]) {
      this.cancelInvocationTree(childId, childReason);
    }
    entry.children.clear();
    slot?.fencedInvokes.add(entry.invokeId);
    slot?.pending.delete(entry.invokeId);
    this.invocations.delete(entry.invokeId);
    if (entry.parentInvokeId !== undefined) {
      const parent = this.invocations.get(entry.parentInvokeId);
      parent?.children.delete(entry.invokeId);
    }
    entry.resolve(outcome);
  }

  /** Cancel & fence all currently pending invocations running inside `genId`. */
  cancelGenerationInvocations(genId: number, reason = "Generation cancelled"): void {
    const slot = this.slots.get(genId);
    if (!slot) return;
    for (const invokeId of [...slot.pending.keys()]) {
      this.cancelInvocationTree(invokeId, reason);
    }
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
    for (const entry of [...slot.pending.values()]) {
      entry.fenced = true;
      slot.fencedInvokes.add(entry.invokeId);
      if (!entry.hostAbort.signal.aborted) {
        entry.hostAbort.abort(new Error(reason));
      }
      this.settleInvocation(entry, { ok: false, error: reason, aborted: true });
    }
  }
}
