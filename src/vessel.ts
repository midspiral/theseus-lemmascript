import { appendFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { Worker } from "node:worker_threads";

import {
  canAbortSwap,
  canApplyLiveEffect,
  canBeginReclaim,
  canBeginShadow,
  canCommit,
  canFinishReclaim,
  canRollback,
  canStage,
  canStartStep,
  canUseRollbackAnchor,
  capsSafe,
  childIsShadow,
  generationValid,
  isAuthorizedLive,
  nextRollbackAnchor,
  resolveProtocol,
  type Contribution,
  type GenRecord,
  type Invocation,
  type ModuleSpec,
  type Step,
  type SwapPhase,
} from "./kernel.ts";
import {
  EVOLVE_CAP,
  ROOT_CAP,
  type Blueprint,
  type CallOutcome,
  type EvolutionOutcome,
  type ProtocolInfo,
  type VesselOptions,
} from "./types.ts";

const WORKER_ENTRY = join(dirname(fileURLToPath(import.meta.url)), "worker.mjs");

export class KeelError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "KeelError";
  }
}

interface PendingCall {
  inv: Invocation;
  hostAbort: AbortController;
  children: Set<number>;
  parentInvokeId?: number;
  timer?: NodeJS.Timeout;
  settled: boolean;
  resolve: (out: CallOutcome<unknown>) => void;
}

interface WorkerSlot {
  genId: number;
  worker: Worker;
  shadow: boolean;
  terminated: boolean;
  pending: Map<number, PendingCall>;
}

function toModuleSpecs(bp: Blueprint): ModuleSpec[] {
  return bp.modules.map(m => ({ id: m.id, caps: new Set(m.caps) }));
}

async function raceAbort<T>(
  promise: Promise<T>,
  signal: AbortSignal,
): Promise<{ aborted: true } | { aborted: false; value: T }> {
  if (signal.aborted) {
    promise.catch(() => {});
    return { aborted: true };
  }
  let onAbort: (() => void) | undefined;
  try {
    const res = await Promise.race([
      promise.then(value => ({ aborted: false as const, value })),
      new Promise<{ aborted: true }>((resolve) => {
        onAbort = () => resolve({ aborted: true });
        signal.addEventListener("abort", onAbort, { once: true });
      }),
    ]);
    if (res.aborted) promise.catch(() => {});
    return res;
  } finally {
    if (onAbort) signal.removeEventListener("abort", onAbort);
  }
}

/**
 * Theseus Vessel — the minimal protected host control plane.
 *
 * Every safety-critical transition delegates to the Dafny-verified guards in `src/kernel.ts`.
 * Design boundary: Theseus enforces *when* evidence must be checked (`preBootGate` before
 * Worker boot, `shadowGate` before commit), while the application decides *what* constitutes
 * evidence.
 */
export class Vessel {
  private gens = new Map<number, GenRecord>();
  private blueprints = new Map<number, Blueprint>();
  private slots = new Map<number, WorkerSlot>();
  private cells = new Map<string, unknown>();
  private shadowCells = new Map<number, Map<string, unknown>>();
  private steps: Step[] = [];
  private invs: Invocation[] = [];
  private calls = new Map<number, PendingCall>();

  private activeGenId = 0;
  private rollbackGenId = -1;
  private swap: SwapPhase = { tag: "idle" };
  private nextGenId = 1;
  private nextStepId = 1;
  private nextInvokeId = 1;

  private isShutDown = false;
  private booting = false;
  private readonly shutdownCtrl = new AbortController();
  private readonly preBootGate?: VesselOptions["preBootGate"];
  private readonly shadowGate?: VesselOptions["shadowGate"];
  private readonly bootTimeoutMs: number;
  private readonly shadowTimeoutMs: number;
  private readonly autoReclaim: boolean;
  private readonly logPath?: string;

  constructor(bootstrap: Blueprint, options: VesselOptions = {}) {
    this.preBootGate = options.preBootGate;
    this.shadowGate = options.shadowGate;
    this.bootTimeoutMs = options.bootTimeoutMs ?? 5000;
    this.shadowTimeoutMs = options.shadowTimeoutMs ?? 2000;
    this.autoReclaim = options.autoReclaim ?? true;
    this.logPath = options.logPath;

    if (this.logPath && existsSync(this.logPath)) {
      for (const line of readFileSync(this.logPath, "utf8").split("\n").filter(Boolean)) {
        const rec = JSON.parse(line) as { key: string; value: unknown };
        this.cells.set(rec.key, structuredClone(rec.value));
      }
    }

    const bp0 = structuredClone(bootstrap);
    if (!generationValid(toModuleSpecs(bp0), bp0.protocols, bp0.contributions)) {
      throw new KeelError("Bootstrap generation (gen 0) failed generationValid()");
    }
    this.gens.set(0, {
      genId: 0,
      parentId: -1,
      valid: true,
      capsSafe: true,
      preBootPassed: false,
      shadowPassed: true,
      committed: false,
      reclaiming: false,
      terminated: false,
    });
    this.blueprints.set(0, bp0);
  }

  // --- Durable Session State Cells (outside Worker heaps) ---

  readCell<T = unknown>(sessionId: number, name: string): T | undefined {
    const val = this.cells.get(`${sessionId}:${name}`);
    return val === undefined ? undefined : (structuredClone(val) as T);
  }

  writeCell(sessionId: number, name: string, value: unknown): void {
    const key = `${sessionId}:${name}`;
    const cloned = structuredClone(value);
    this.cells.set(key, cloned);
    if (this.logPath) {
      mkdirSync(dirname(this.logPath), { recursive: true });
      appendFileSync(this.logPath, JSON.stringify({ key, value: cloned }) + "\n", "utf8");
    }
  }

  private cloneCells(): Map<string, unknown> {
    const copy = new Map<string, unknown>();
    for (const [k, v] of this.cells.entries()) copy.set(k, structuredClone(v));
    return copy;
  }

  // --- Read-Only Inspection ---

  getActiveGenId(): number { return this.activeGenId; }
  getRollbackGenId(): number { return this.rollbackGenId; }
  getSwapPhase(): SwapPhase { return this.swap; }
  getGen(genId: number): GenRecord | undefined {
    const g = this.gens.get(genId);
    return g ? { ...g } : undefined;
  }
  getBlueprint(genId = this.activeGenId): Blueprint | undefined {
    const bp = this.blueprints.get(genId);
    return bp ? structuredClone(bp) : undefined;
  }
  isWorkerAlive(genId: number): boolean {
    const s = this.slots.get(genId);
    return !!s && !s.terminated;
  }
  resolve(protocolId: string, genId = this.activeGenId): Contribution[] {
    const bp = this.blueprints.get(genId);
    return bp ? resolveProtocol(bp.contributions, protocolId) : [];
  }
  listProtocols(genId = this.activeGenId): ProtocolInfo[] {
    const bp = this.blueprints.get(genId);
    if (!bp) return [];
    return bp.protocols.map(p => ({
      ...p,
      contributors: resolveProtocol(bp.contributions, p.id),
    }));
  }

  // --- Boot (Gen 0 verified by preBootGate BEFORE spawning Worker) ---

  async boot(): Promise<void> {
    if (this.isShutDown) throw new KeelError("Vessel is shut down");
    const bp0 = this.blueprints.get(0)!;
    const gen0 = this.gens.get(0)!;
    if (this.booting || gen0.committed || this.isWorkerAlive(0)) {
      throw new KeelError("Vessel already booted or booting");
    }
    this.booting = true;
    try {
      if (this.preBootGate) {
        let raced: { aborted: true } | { aborted: false; value: { ok: boolean; error?: string } };
        try {
          raced = await raceAbort(
            this.preBootGate(this, structuredClone(bp0), {
              genId: 0,
              isBootstrap: true,
              signal: this.shutdownCtrl.signal,
            }),
            this.shutdownCtrl.signal,
          );
        } catch (err) {
          throw new KeelError(`Gen 0 preBootGate threw: ${err instanceof Error ? err.message : String(err)}`);
        }
        if (raced.aborted || this.isShutDown) {
          throw new KeelError("Vessel shut down during Gen 0 preBootGate");
        }
        if (!raced.value.ok) {
          throw new KeelError(`Gen 0 rejected by preBootGate: ${raced.value.error ?? "rejected"}`);
        }
      }

      gen0.preBootPassed = true;
      const res = await this.spawnWorker(0, bp0, false);
      if (this.isShutDown) {
        gen0.preBootPassed = false;
        await this.terminateWorker(0);
        throw new KeelError("Vessel shut down during Gen 0 boot");
      }
      if (!res.ok) {
        gen0.preBootPassed = false;
        await this.terminateWorker(0);
        throw new KeelError(`Gen 0 boot failed: ${res.error}`);
      }
      gen0.committed = true;
    } finally {
      this.booting = false;
    }
  }

  // --- Two-Gate Verified Self-Modification ---

  async evolve(params: {
    proposerCaps: Set<string>;
    blueprint: Blueprint;
    baseGenId?: number;
    originInvokeId?: number;
    abortSignal?: AbortSignal;
  }): Promise<EvolutionOutcome> {
    const originInvokeId = params.originInvokeId ?? -1;
    const signal = params.abortSignal
      ? AbortSignal.any([params.abortSignal, this.shutdownCtrl.signal])
      : this.shutdownCtrl.signal;
    const originDead = () =>
      this.isShutDown ||
      signal.aborted ||
      (originInvokeId >= 0 && !isAuthorizedLive(this.invs, this.steps, originInvokeId));

    if (originDead()) return { ok: false, stage: "aborted", reason: "Origin aborted before staging" };

    const activeGen = this.gens.get(this.activeGenId);
    if (!activeGen || !activeGen.committed) {
      return { ok: false, stage: "rejected_stale", reason: "Active generation is not booted/committed" };
    }

    const originInv =
      originInvokeId >= 0 ? this.invs.find(i => i.invokeId === originInvokeId) : undefined;
    if (
      originInvokeId >= 0 &&
      originInv &&
      params.baseGenId !== undefined &&
      params.baseGenId !== originInv.genId
    ) {
      return {
        ok: false,
        stage: "rejected_stale",
        reason: `Stale origin: invocation ${originInvokeId} belongs to gen ${originInv.genId}, not baseGenId ${params.baseGenId}`,
      };
    }

    const baseGenId = params.baseGenId ?? (originInv ? originInv.genId : this.activeGenId);
    if (baseGenId !== this.activeGenId) {
      return { ok: false, stage: "rejected_stale", reason: `Stale baseGenId ${baseGenId} !== active ${this.activeGenId}` };
    }

    // Snapshot candidate blueprint ONCE before any checks or async awaits (eliminates TOCTOU).
    const stagedBp = structuredClone(params.blueprint);
    const mods = toModuleSpecs(stagedBp);
    if (!capsSafe(params.proposerCaps, mods, EVOLVE_CAP, ROOT_CAP)) {
      return { ok: false, stage: "rejected_caps", reason: "Capability non-escalation check failed" };
    }
    if (!generationValid(mods, stagedBp.protocols, stagedBp.contributions)) {
      return { ok: false, stage: "rejected_invalid", reason: "Generation well-formedness check failed" };
    }
    if (!canStage(this.swap, baseGenId, this.activeGenId, originInvokeId, this.invs, this.steps, true, true)) {
      return { ok: false, stage: originDead() ? "aborted" : "rejected_stale", reason: "Cannot stage (swap busy or origin unauthorized)" };
    }

    const candId = this.nextGenId++;
    const cand: GenRecord = {
      genId: candId,
      parentId: this.activeGenId,
      valid: true,
      capsSafe: true,
      preBootPassed: false,
      shadowPassed: false,
      committed: false,
      reclaiming: false,
      terminated: false,
    };
    this.gens.set(candId, cand);
    this.blueprints.set(candId, stagedBp);
    this.swap = { tag: "staged", candidateId: candId, originInvokeId };

    const cleanup = async () => {
      if (canAbortSwap(this.swap) && this.swap.tag !== "idle" && this.swap.candidateId === candId) {
        this.swap = { tag: "idle" };
      }
      this.fenceGeneration(candId, "Candidate aborted");
      this.shadowCells.delete(candId);
      if (canBeginReclaim(cand, this.activeGenId, this.rollbackGenId, this.swap, this.steps)) {
        cand.reclaiming = true;
        await this.terminateWorker(candId);
        if (canFinishReclaim(cand)) cand.terminated = true;
      } else {
        await this.terminateWorker(candId);
      }
    };

    let stage: "preboot" | "shadow" = "preboot";
    try {
      // Gate 1: Static preBootGate BEFORE spawning any candidate Worker.
      if (this.preBootGate) {
        const gateRaced = await raceAbort(
          this.preBootGate(this, structuredClone(stagedBp), {
            genId: candId,
            isBootstrap: false,
            signal,
          }),
          signal,
        );
        if (gateRaced.aborted || originDead()) {
          await cleanup();
          return { ok: false, genId: candId, stage: "aborted", reason: "Aborted during preBootGate" };
        }
        if (!gateRaced.value.ok) {
          await cleanup();
          return { ok: false, genId: candId, stage: "rejected_preboot", reason: gateRaced.value.error ?? "Rejected by preBootGate" };
        }
      }
      cand.preBootPassed = true;

      if (originDead()) {
        await cleanup();
        return { ok: false, genId: candId, stage: "aborted", reason: "Aborted before shadow boot" };
      }
      if (!canBeginShadow(this.swap, cand)) {
        await cleanup();
        return { ok: false, genId: candId, stage: "aborted", reason: "canBeginShadow guard failed" };
      }
      this.swap = { tag: "shadow", candidateId: candId, originInvokeId };
      stage = "shadow";

      // Boot shadow Worker from the immutable `stagedBp` snapshot (never `params.blueprint`).
      const bootRaced = await raceAbort(this.spawnWorker(candId, stagedBp, true), signal);
      if (bootRaced.aborted || originDead()) {
        await cleanup();
        return { ok: false, genId: candId, stage: "aborted", reason: "Aborted during shadow boot" };
      }
      if (!bootRaced.value.ok) {
        await cleanup();
        return { ok: false, genId: candId, stage: "boot_failed", reason: bootRaced.value.error };
      }

      // Gate 2: Empirical shadowGate inside isolated Worker against cloned cells.
      if (this.shadowGate) {
        this.shadowCells.set(candId, this.cloneCells());
        const shadowRaced = await raceAbort(this.shadowGate(this, candId, signal), signal);
        this.fenceGeneration(candId, "Shadow gate ended");
        if (shadowRaced.aborted || originDead()) {
          await cleanup();
          return { ok: false, genId: candId, stage: "aborted", reason: "Aborted during shadowGate" };
        }
        if (!shadowRaced.value.ok) {
          await cleanup();
          return { ok: false, genId: candId, stage: "rejected_shadow", reason: shadowRaced.value.error ?? "Rejected by shadowGate" };
        }
      } else {
        this.fenceGeneration(candId, "Shadow phase ended");
      }

      cand.shadowPassed = true;
      if (originDead() || !canCommit(this.swap, cand, this.invs, this.steps)) {
        await cleanup();
        return { ok: false, genId: candId, stage: "aborted", reason: "Origin unauthorized at commit" };
      }

      // Atomic commit: promote Worker to live, flip activeGenId & rollbackGenId.
      const slot = this.slots.get(candId);
      if (slot) slot.shadow = false;
      cand.committed = true;
      this.rollbackGenId = this.activeGenId;
      this.activeGenId = candId;
      this.swap = { tag: "idle" };
      this.shadowCells.delete(candId);
    } catch (err) {
      await cleanup();
      return {
        ok: false,
        genId: candId,
        stage: originDead() ? "aborted" : stage === "preboot" ? "rejected_preboot" : "rejected_shadow",
        reason: err instanceof Error ? err.message : String(err),
      };
    }

    if (this.autoReclaim) await this.reclaimEligible();
    return { ok: true, genId: candId, stage: "committed" };
  }

  // --- RCU-Pinned Step Execution, Rollback & Split-Phase Reclamation ---

  runStep<T = unknown>(
    sessionId: number,
    target: { moduleId: string; exportName: string },
    payload: unknown,
    timeoutMs?: number,
  ): { step: Step; invokeId: number; abort: () => void; promise: Promise<CallOutcome<T>> } {
    const activeGen = this.gens.get(this.activeGenId)!;
    if (this.isShutDown || !canStartStep(activeGen, this.steps, sessionId)) {
      throw new KeelError(`Cannot start step for session ${sessionId} on gen ${this.activeGenId}`);
    }
    const step: Step = {
      stepId: this.nextStepId++,
      sessionId,
      genId: this.activeGenId,
      aborting: false,
    };
    this.steps.push(step);

    const handle = this.invokeWorker<T>(step.genId, {
      moduleId: target.moduleId,
      exportName: target.exportName,
      payload,
      sessionId,
      stepId: step.stepId,
      shadow: false,
      timeoutMs,
    });

    const promise = handle.promise.finally(() => {
      this.steps = this.steps.filter(s => s.stepId !== step.stepId);
      this.fenceStep(step.stepId);
      if (this.autoReclaim) void this.reclaimEligible();
    });

    return {
      step,
      invokeId: handle.invokeId,
      abort: () => {
        step.aborting = true;
        this.fenceStep(step.stepId);
        handle.abort("Step aborted");
      },
      promise,
    };
  }

  invokeInGen<T = unknown>(
    genId: number,
    sessionId: number,
    target: { moduleId: string; exportName: string },
    payload: unknown,
    timeoutMs?: number,
  ): Promise<CallOutcome<T>> {
    const slot = this.slots.get(genId);
    const gen = this.gens.get(genId);
    const shadow = !gen || !gen.committed || (slot?.shadow ?? true);
    return this.invokeWorker<T>(genId, {
      moduleId: target.moduleId,
      exportName: target.exportName,
      payload,
      sessionId,
      stepId: -1,
      shadow,
      timeoutMs: timeoutMs ?? (shadow ? this.shadowTimeoutMs : undefined),
    }).promise;
  }

  rollback(targetId = this.rollbackGenId): void {
    const active = this.gens.get(this.activeGenId);
    const target = this.gens.get(targetId);
    if (!active || !target || !canRollback(this.swap, active, target, this.rollbackGenId)) {
      throw new KeelError(`Cannot rollback from gen ${this.activeGenId} to ${targetId}`);
    }
    const parent = target.parentId >= 0 ? this.gens.get(target.parentId) : undefined;
    const parentUsable = parent ? canUseRollbackAnchor(parent) : false;
    this.activeGenId = targetId;
    this.rollbackGenId = nextRollbackAnchor(target, parentUsable);
  }

  async reclaimGeneration(genId: number): Promise<boolean> {
    const g = this.gens.get(genId);
    if (!g || !canBeginReclaim(g, this.activeGenId, this.rollbackGenId, this.swap, this.steps)) {
      return false;
    }
    g.reclaiming = true;
    await this.terminateWorker(g.genId);
    if (canFinishReclaim(g)) {
      g.terminated = true;
      return true;
    }
    return false;
  }

  async reclaimEligible(): Promise<number[]> {
    const reclaimed: number[] = [];
    for (const g of this.gens.values()) {
      if (await this.reclaimGeneration(g.genId)) {
        reclaimed.push(g.genId);
      }
    }
    return reclaimed;
  }

  async shutdown(): Promise<void> {
    this.isShutDown = true;
    this.shutdownCtrl.abort(new Error("Vessel shut down"));
    for (const gId of [...this.slots.keys()]) {
      await this.terminateWorker(gId);
    }
    this.steps = [];
  }

  // --- Worker Thread Lifecycle & Capability Membrane ---

  private spawnWorker(
    genId: number,
    bp: Blueprint,
    shadow: boolean,
  ): Promise<{ ok: true } | { ok: false; error: string }> {
    const worker = new Worker(WORKER_ENTRY, {
      workerData: {
        genId,
        modules: bp.modules.map(m => ({
          id: m.id,
          source: m.source,
          filePath: m.filePath,
          lang: m.lang,
        })),
        requiredExports: bp.contributions.map(c => ({
          contribId: c.id,
          protocolId: c.protocolId,
          moduleId: c.moduleId,
          exportName: c.exportName,
        })),
      },
    });
    const slot: WorkerSlot = { genId, worker, shadow, terminated: false, pending: new Map() };
    this.slots.set(genId, slot);

    return new Promise((resolve) => {
      let ready = false;
      const done = (r: { ok: true } | { ok: false; error: string }) => {
        if (ready) return;
        ready = true;
        clearTimeout(timer);
        resolve(r);
      };
      const timer = setTimeout(() => {
        void this.terminateWorker(genId);
        done({ ok: false, error: `Gen ${genId} boot timed out after ${this.bootTimeoutMs}ms` });
      }, this.bootTimeoutMs);

      worker.on("message", (msg: Record<string, unknown>) => {
        if (msg.type === "ready") {
          done(msg.ok ? { ok: true } : { ok: false, error: String(msg.error ?? "Boot failed") });
          return;
        }
        if (msg.type === "cap_req") {
          const req = msg.req as { callId: number; invokeId: number; moduleId: string; op: string; args: Record<string, unknown> };
          void this.handleCapCall(genId, req).then((res) => {
            if (!slot.terminated) worker.postMessage({ type: "cap_res", res });
          });
          return;
        }
        if (msg.type === "result") {
          const call = slot.pending.get(Number(msg.invokeId));
          if (!call || call.settled) return;
          if (call.inv.fenced) {
            this.settleCall(call, { ok: false, aborted: true, error: "Invocation fenced" });
          } else if (msg.ok) {
            this.settleCall(call, { ok: true, value: msg.value });
          } else {
            this.settleCall(call, { ok: false, aborted: Boolean(msg.aborted), error: String(msg.error ?? "Failed") });
          }
        }
      });

      worker.on("error", (err) => {
        const msg = err instanceof Error ? err.message : String(err);
        done({ ok: false, error: msg });
        this.failSlot(slot, msg);
      });
      worker.on("exit", (code) => {
        slot.terminated = true;
        if (!ready) done({ ok: false, error: `Worker exited during boot (code ${code})` });
        this.failSlot(slot, `Worker for gen ${genId} exited (code ${code})`);
      });
    });
  }

  private invokeWorker<T>(
    genId: number,
    opts: {
      moduleId: string;
      exportName: string;
      payload: unknown;
      sessionId: number;
      stepId: number;
      shadow: boolean;
      timeoutMs?: number;
      parentInvokeId?: number;
    },
  ): { invokeId: number; abort: (reason?: string) => void; promise: Promise<CallOutcome<T>> } {
    const slot = this.slots.get(genId);
    const invokeId = this.nextInvokeId++;
    if (!slot || slot.terminated) {
      return {
        invokeId,
        abort: () => {},
        promise: Promise.resolve({ ok: false, error: `Worker for gen ${genId} not alive` }),
      };
    }

    const inv: Invocation = {
      invokeId,
      stepId: opts.stepId,
      genId,
      shadow: opts.shadow,
      active: true,
      fenced: false,
    };
    this.invs.push(inv);

    let resolveCall!: (out: CallOutcome<unknown>) => void;
    const promise = new Promise<CallOutcome<unknown>>((r) => { resolveCall = r; });
    const call: PendingCall = {
      inv,
      hostAbort: new AbortController(),
      children: new Set(),
      parentInvokeId: opts.parentInvokeId,
      settled: false,
      resolve: resolveCall,
    };
    if (opts.parentInvokeId !== undefined) {
      this.calls.get(opts.parentInvokeId)?.children.add(invokeId);
    }
    slot.pending.set(invokeId, call);
    this.calls.set(invokeId, call);

    if (opts.timeoutMs && opts.timeoutMs > 0) {
      call.timer = setTimeout(() => {
        this.cancelCall(invokeId, `Invocation timed out after ${opts.timeoutMs}ms`);
      }, opts.timeoutMs);
    }

    try {
      slot.worker.postMessage({
        type: "invoke",
        invokeId,
        moduleId: opts.moduleId,
        exportName: opts.exportName,
        payload: opts.payload,
        sessionId: opts.sessionId,
        shadow: opts.shadow,
      });
    } catch (err) {
      this.settleCall(call, {
        ok: false,
        error: err instanceof Error ? err.message : String(err),
      });
    }

    return {
      invokeId,
      abort: (reason = "Invocation aborted") => this.cancelCall(invokeId, reason),
      promise: promise as Promise<CallOutcome<T>>,
    };
  }

  private cancelCall(invokeId: number, reason: string): void {
    const call = this.calls.get(invokeId);
    if (!call || call.settled) return;
    call.inv.fenced = true;
    if (!call.hostAbort.signal.aborted) call.hostAbort.abort(new Error(reason));
    const slot = this.slots.get(call.inv.genId);
    if (slot && !slot.terminated) slot.worker.postMessage({ type: "abort", invokeId });
    for (const childId of [...call.children]) this.cancelCall(childId, reason);
    this.settleCall(call, { ok: false, aborted: true, error: reason });
  }

  private settleCall(call: PendingCall, outcome: CallOutcome<unknown>): void {
    if (call.settled) return;
    call.settled = true;
    if (call.timer) clearTimeout(call.timer);
    call.inv.active = false;
    call.inv.fenced = true;
    if (!call.hostAbort.signal.aborted) call.hostAbort.abort(new Error("Invocation ended"));
    for (const childId of [...call.children]) this.cancelCall(childId, "Parent invocation ended");
    this.slots.get(call.inv.genId)?.pending.delete(call.inv.invokeId);
    this.calls.delete(call.inv.invokeId);
    if (call.parentInvokeId !== undefined) {
      this.calls.get(call.parentInvokeId)?.children.delete(call.inv.invokeId);
    }
    this.invs = this.invs.filter(i => i.invokeId !== call.inv.invokeId);
    call.resolve(outcome);
  }

  private fenceGeneration(genId: number, reason: string): void {
    const slot = this.slots.get(genId);
    if (!slot) return;
    for (const id of [...slot.pending.keys()]) this.cancelCall(id, reason);
  }

  private fenceStep(stepId: number): void {
    for (const call of [...this.calls.values()]) {
      if (call.inv.stepId === stepId) call.inv.fenced = true;
    }
  }

  private failSlot(slot: WorkerSlot, reason: string): void {
    for (const id of [...slot.pending.keys()]) this.cancelCall(id, reason);
  }

  private async terminateWorker(genId: number): Promise<void> {
    const slot = this.slots.get(genId);
    if (!slot || slot.terminated) return;
    slot.terminated = true;
    this.failSlot(slot, `Gen ${genId} terminated`);
    try { await slot.worker.terminate(); } catch { /* already exiting */ }
  }

  private async handleCapCall(
    genId: number,
    req: { callId: number; invokeId: number; moduleId: string; op: string; args: Record<string, unknown> },
  ): Promise<{ callId: number; ok: boolean; value?: unknown; error?: string }> {
    const call = this.calls.get(req.invokeId);
    if (!call || call.settled || call.inv.fenced || !call.inv.active || call.hostAbort.signal.aborted) {
      return { callId: req.callId, ok: false, error: "Capability denied: invocation aborted/fenced" };
    }
    const gen = this.gens.get(genId);
    const bp = this.blueprints.get(genId);
    const mod = bp?.modules.find(m => m.id === req.moduleId);
    if (!gen || !bp || !mod) {
      return { callId: req.callId, ok: false, error: `Unknown module "${req.moduleId}" in gen ${genId}` };
    }
    const callerCaps = new Set(mod.caps);
    const need = (cap: string) => callerCaps.has(cap) ? null : `Capability denied: "${req.moduleId}" lacks "${cap}"`;

    try {
      switch (req.op) {
        case "cell.get": {
          const err = need("cap:state-read");
          if (err) return { callId: req.callId, ok: false, error: err };
          const key = `${Number(req.args.sessionId)}:${String(req.args.name)}`;
          const raw = call.inv.shadow ? this.shadowCells.get(genId)?.get(key) : this.cells.get(key);
          return { callId: req.callId, ok: true, value: raw === undefined ? null : structuredClone(raw) };
        }
        case "cell.set": {
          const err = need("cap:state-write");
          if (err) return { callId: req.callId, ok: false, error: err };
          const sid = Number(req.args.sessionId);
          const name = String(req.args.name);
          if (call.inv.shadow) {
            const map = this.shadowCells.get(genId);
            if (!map) return { callId: req.callId, ok: false, error: "Shadow cells closed" };
            map.set(`${sid}:${name}`, structuredClone(req.args.value));
            return { callId: req.callId, ok: true, value: true };
          }
          if (!canApplyLiveEffect(call.inv, gen, this.steps)) {
            return { callId: req.callId, ok: false, error: "Live effect denied by kernel guard (canApplyLiveEffect)" };
          }
          this.writeCell(sid, name, req.args.value);
          return { callId: req.callId, ok: true, value: true };
        }
        case "protocol.list":
          return { callId: req.callId, ok: true, value: this.listProtocols(genId) };
        case "protocol.resolve":
          return { callId: req.callId, ok: true, value: this.resolve(String(req.args.protocolId), genId) };
        case "protocol.invoke": {
          const contribs = this.resolve(String(req.args.protocolId), genId);
          const chosen = req.args.contribId
            ? contribs.find(c => c.id === String(req.args.contribId))
            : contribs[0];
          if (!chosen) return { callId: req.callId, ok: false, error: `No contributor for "${String(req.args.protocolId)}"` };
          const childShadow = childIsShadow(call.inv.shadow, gen.committed);
          const out = await this.invokeWorker(genId, {
            moduleId: chosen.moduleId,
            exportName: chosen.exportName,
            payload: req.args.payload,
            sessionId: Number(req.args.sessionId ?? 1),
            stepId: call.inv.stepId,
            shadow: childShadow,
            timeoutMs: childShadow ? this.shadowTimeoutMs : undefined,
            parentInvokeId: call.inv.invokeId,
          }).promise;
          if (call.inv.fenced || call.hostAbort.signal.aborted) {
            return { callId: req.callId, ok: false, error: "Capability denied: invocation aborted/fenced" };
          }
          return out.ok
            ? { callId: req.callId, ok: true, value: out.value }
            : { callId: req.callId, ok: false, error: out.error };
        }
        case "blueprint.get": {
          const err = need(EVOLVE_CAP);
          if (err) return { callId: req.callId, ok: false, error: err };
          return { callId: req.callId, ok: true, value: structuredClone(bp) };
        }
        case "evolve": {
          const err = need(EVOLVE_CAP);
          if (err) return { callId: req.callId, ok: false, error: err };
          if (call.inv.shadow) return { callId: req.callId, ok: false, error: "Nested evolution blocked in shadow mode" };
          const outcome = await this.evolve({
            proposerCaps: callerCaps,
            baseGenId: genId,
            originInvokeId: call.inv.invokeId,
            blueprint: req.args.blueprint as Blueprint,
            abortSignal: call.hostAbort.signal,
          });
          return { callId: req.callId, ok: true, value: outcome };
        }
        default:
          return { callId: req.callId, ok: false, error: `Unknown capability op "${req.op}"` };
      }
    } catch (err) {
      return { callId: req.callId, ok: false, error: err instanceof Error ? err.message : String(err) };
    }
  }
}
