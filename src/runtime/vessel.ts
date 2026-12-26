import {
  canAbortSwap,
  canAuthorize,
  canBeginShadow,
  canCommitGeneration,
  canProposeCaps,
  canRollback,
  canStageGeneration,
  canStartStep,
  canTerminateGeneration,
  countPinnedSteps,
  markStepAborting,
  nextRollbackAnchor,
  removeStep,
  type GenRecord,
  type InFlightStep,
  type SwapPhase,
} from "../kernel/keel.ts";
import {
  generationCapsSafe,
  generationWellFormed,
  resolvePriorityChain,
  type Contribution,
  type ModuleSpec,
  type ProtocolDef,
} from "../kernel/protocols.ts";
import { DurableVoyageLog } from "./log.ts";
import { WorkerThreadRuntime, type ActiveInvocation } from "./worker-driver.ts";
import type {
  GenerationBlueprint,
  HostCapCall,
  HostCapReply,
  ProtocolIntrospection,
  SymbolicCallOutcome,
} from "./types.ts";

export const PROPOSE_CAP = "cap:propose-gen";
export const ROOT_CAP = "cap:root";

export class KeelBoundaryError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "KeelBoundaryError";
  }
}

export interface EvolutionOutcome {
  ok: boolean;
  genId?: number;
  stage: "rejected_caps" | "rejected_wellformed" | "boot_failed" | "shadow_failed" | "committed";
  reason?: string;
}

export interface VesselOptions {
  logPath?: string;
  /** Initial virtual notes store accessible via `cap:fs-read` / `cap:fs-write`. */
  initialNotes?: Record<string, string>;
  /** When true, workers are spawned for generations (disable for pure kernel MBT without workers). */
  useWorkers?: boolean;
  /** Optional shadow test runner invoked during `proposeAndEvolve`. */
  shadowRunner?: (vessel: Vessel, candidateGenId: number) => Promise<{ ok: boolean; error?: string }>;
  /** Default shadow invocation timeout in ms (catches infinite loops in self-authored plugins). */
  shadowTimeoutMs?: number;
}

function toModuleSpecs(blueprint: GenerationBlueprint): ModuleSpec[] {
  return blueprint.modules.map(m => ({
    id: m.id,
    version: m.version,
    caps: new Set(m.caps),
  }));
}

/**
 * Protected Control Plane ("Vessel") of Theseus.
 *
 * All safety-critical state transitions flow through the LemmaScript-verified
 * predicates in `src/kernel/keel.ts` and `src/kernel/protocols.ts`.
 * Session state lives in `DurableVoyageLog` (outside worker heaps), and plugin
 * code executes in isolated Node Worker Threads via `WorkerThreadRuntime`.
 */
export class Vessel {
  readonly log: DurableVoyageLog;
  readonly workers: WorkerThreadRuntime;
  readonly notes: Map<string, string>;

  private gens = new Map<number, GenRecord>();
  private blueprints = new Map<number, GenerationBlueprint>();
  private nextGenId = 1;
  private activeGenId = 0;
  private rollbackGenId = -1;
  private swap: SwapPhase = { tag: "idle" };
  private steps: InFlightStep[] = [];
  private nextStepId = 1;

  private activeInvocations = new Map<number, ActiveInvocation<unknown>>();
  private shadowCells = new Map<number, Map<string, unknown>>();
  private readonly useWorkers: boolean;
  private readonly shadowRunner?: VesselOptions["shadowRunner"];
  private readonly shadowTimeoutMs: number;

  constructor(bootstrapBlueprint: GenerationBlueprint, options: VesselOptions = {}) {
    this.log = new DurableVoyageLog(options.logPath);
    this.notes = new Map(Object.entries(options.initialNotes ?? {}));
    this.useWorkers = options.useWorkers ?? true;
    this.shadowRunner = options.shadowRunner;
    this.shadowTimeoutMs = options.shadowTimeoutMs ?? 1500;
    this.workers = new WorkerThreadRuntime((genId, isShadow, req) =>
      this.handleCapCall(genId, isShadow, req),
    );

    const mods = toModuleSpecs(bootstrapBlueprint);
    if (!generationWellFormed(mods, bootstrapBlueprint.protocols, bootstrapBlueprint.contributions)) {
      throw new KeelBoundaryError("Bootstrap generation (gen 0) failed generationWellFormed()");
    }

    const gen0: GenRecord = {
      genId: 0,
      parentId: -1,
      wellFormed: true,
      capsSafe: true,
      shadowPassed: true,
      committed: true,
      terminated: false,
    };
    this.gens.set(0, gen0);
    this.blueprints.set(0, structuredClone(bootstrapBlueprint));
  }

  /** Boot the bootstrap generation (gen 0) Worker Thread. */
  async boot(): Promise<void> {
    if (!this.useWorkers) return;
    const bp0 = this.blueprints.get(0)!;
    const res = await this.workers.spawnGeneration(0, bp0, { isShadow: false });
    if (!res.ok) {
      throw new Error(`Failed to boot generation 0: ${res.error}`);
    }
  }

  // --- Read-only Inspection (mirrors specs/keel.qnt) ---

  getActiveGenId(): number {
    return this.activeGenId;
  }

  getRollbackGenId(): number {
    return this.rollbackGenId;
  }

  getSwapPhase(): SwapPhase {
    return this.swap;
  }

  getGenRecord(genId: number): GenRecord | undefined {
    const g = this.gens.get(genId);
    return g ? { ...g } : undefined;
  }

  getAllGenRecords(): Map<number, GenRecord> {
    const out = new Map<number, GenRecord>();
    for (const [k, v] of this.gens.entries()) out.set(k, { ...v });
    return out;
  }

  getBlueprint(genId: number): GenerationBlueprint | undefined {
    return this.blueprints.get(genId);
  }

  getInFlightSteps(): readonly InFlightStep[] {
    return this.steps;
  }

  getNextGenId(): number {
    return this.nextGenId;
  }

  getNextStepId(): number {
    return this.nextStepId;
  }

  /** Introspect all live open protocols in `genId` (defaults to active generation). */
  introspectProtocols(genId = this.activeGenId): ProtocolIntrospection[] {
    const bp = this.blueprints.get(genId);
    if (!bp) return [];
    return bp.protocols.map((p: ProtocolDef) => {
      const resolved = resolvePriorityChain(bp.contributions, p.id);
      return {
        id: p.id,
        owner: p.owner,
        policy: p.policy,
        requiredCap: p.requiredCap,
        contributors: resolved.map((c: Contribution) => ({
          id: c.id,
          owner: c.owner,
          priority: c.priority,
          target: { ...c.target },
        })),
      };
    });
  }

  /** Resolve a protocol's contributions in `genId` via the verified `resolvePriorityChain`. */
  resolveProtocol(protocolId: string, genId = this.activeGenId): Contribution[] {
    const bp = this.blueprints.get(genId);
    if (!bp) return [];
    return resolvePriorityChain(bp.contributions, protocolId);
  }

  // --- Verified Kernel Transitions (1-to-1 with keel.ts & specs/keel.qnt) ---

  /**
   * Transition 1: Stage a candidate generation.
   * Enforces verified `canProposeCaps`, `generationCapsSafe`, `generationWellFormed`,
   * and `canStageGeneration` before allocating a generation ID or spawning any Worker.
   */
  stageGeneration(params: {
    proposerCaps: Set<string>;
    requestedCapsUnion?: Set<string>;
    blueprint?: GenerationBlueprint;
    wellFormedOverride?: boolean;
    allowRootProposer?: boolean;
  }): number {
    const proposerAllowed = params.proposerCaps.has(PROPOSE_CAP);
    let wellFormed: boolean;
    let capsSafe: boolean;

    if (params.blueprint) {
      const mods = toModuleSpecs(params.blueprint);
      wellFormed = generationWellFormed(
        mods,
        params.blueprint.protocols,
        params.blueprint.contributions,
      );
      if (params.allowRootProposer && params.proposerCaps.has(ROOT_CAP)) {
        capsSafe = true;
      } else {
        capsSafe = generationCapsSafe(params.proposerCaps, mods, PROPOSE_CAP, ROOT_CAP);
      }
    } else {
      wellFormed = params.wellFormedOverride ?? true;
      const reqCaps = params.requestedCapsUnion ?? new Set<string>();
      capsSafe = canProposeCaps(params.proposerCaps, reqCaps, PROPOSE_CAP, ROOT_CAP);
    }

    if (!canStageGeneration(this.swap, proposerAllowed, wellFormed, capsSafe)) {
      throw new KeelBoundaryError(
        `stageGeneration rejected: swap=${this.swap.tag}, proposerAllowed=${proposerAllowed}, wellFormed=${wellFormed}, capsSafe=${capsSafe}`,
      );
    }

    const genId = this.nextGenId++;
    const rec: GenRecord = {
      genId,
      parentId: this.activeGenId,
      wellFormed,
      capsSafe,
      shadowPassed: false,
      committed: false,
      terminated: false,
    };
    this.gens.set(genId, rec);
    if (params.blueprint) {
      this.blueprints.set(genId, structuredClone(params.blueprint));
    }
    this.swap = { tag: "staged", candidateId: genId };
    this.log.append("gen_staged", { genId });
    return genId;
  }

  /** Transition 2: Enter shadow replay / verification phase for staged candidate. */
  beginShadow(candidateId: number): void {
    if (!canBeginShadow(this.swap, candidateId)) {
      throw new KeelBoundaryError(`beginShadow rejected for candidate ${candidateId}`);
    }
    this.swap = { tag: "shadow", candidateId };
    this.shadowCells.set(candidateId, this.log.cloneCellsForShadow());
  }

  /** Transition 3: Mark shadow verification passed for the active shadow candidate. */
  markShadowPassed(candidateId: number): void {
    if (this.swap.tag !== "shadow" || this.swap.candidateId !== candidateId) {
      throw new KeelBoundaryError(`markShadowPassed rejected for candidate ${candidateId}`);
    }
    const cand = this.gens.get(candidateId);
    if (!cand || cand.terminated || cand.shadowPassed) {
      throw new KeelBoundaryError(`markShadowPassed invalid candidate state for ${candidateId}`);
    }
    this.gens.set(candidateId, { ...cand, shadowPassed: true });
    this.log.append("gen_shadow_passed", { genId: candidateId });
  }

  /** Transition 4: Atomically commit the shadow-verified candidate (starts 2-version RCU coexistence). */
  commitGeneration(candidateId: number): void {
    const cand = this.gens.get(candidateId);
    if (!cand || !canCommitGeneration(this.swap, cand)) {
      throw new KeelBoundaryError(`commitGeneration rejected for candidate ${candidateId}`);
    }
    if (this.useWorkers && this.workers.isAlive(candidateId)) {
      this.workers.promoteToLive(candidateId);
    }
    this.shadowCells.delete(candidateId);
    const oldActive = this.activeGenId;
    this.gens.set(candidateId, { ...cand, committed: true });
    this.activeGenId = candidateId;
    this.rollbackGenId = oldActive;
    this.swap = { tag: "idle" };
    this.log.append("gen_committed", { genId: candidateId, detail: { prevGenId: oldActive } });
  }

  /** Transition 5: Abort a staged or shadow swap. */
  abortSwap(): void {
    if (!canAbortSwap(this.swap) || this.swap.tag === "idle") {
      throw new KeelBoundaryError("abortSwap rejected: swap is already idle");
    }
    const candId = this.swap.candidateId;
    this.shadowCells.delete(candId);
    this.swap = { tag: "idle" };
    this.log.append("gen_aborted", { genId: candId });
  }

  /** Transition 6: Unbrickable rollback to the live rollback anchor (`rollbackGenId`). */
  rollbackGeneration(targetId = this.rollbackGenId): void {
    const activeGen = this.gens.get(this.activeGenId);
    const targetGen = this.gens.get(targetId);
    if (!activeGen || !targetGen || !canRollback(this.swap, activeGen, targetGen, this.rollbackGenId)) {
      throw new KeelBoundaryError(
        `rollbackGeneration rejected: active=${this.activeGenId}, target=${targetId}, rollbackAnchor=${this.rollbackGenId}`,
      );
    }
    const parent = this.gens.get(targetGen.parentId);
    const parentAlive = !!parent && !parent.terminated;
    const nextRb = nextRollbackAnchor(targetGen, parentAlive);
    this.activeGenId = targetId;
    this.rollbackGenId = nextRb;
    this.swap = { tag: "idle" };
    this.log.append("gen_rolled_back", {
      genId: targetId,
      detail: { fromGenId: activeGen.genId, nextRollbackAnchor: nextRb },
    });
  }

  /** Transition 7: Start an effect step pinned to the current `activeGenId` (RCU read-side). */
  startStep(sessionId: number): InFlightStep {
    const activeGen = this.gens.get(this.activeGenId);
    if (!activeGen || !canStartStep(activeGen)) {
      throw new KeelBoundaryError(`startStep rejected on gen ${this.activeGenId}`);
    }
    const step: InFlightStep = {
      stepId: this.nextStepId++,
      sessionId,
      genId: this.activeGenId,
      status: "running",
    };
    this.steps = [...this.steps, step];
    this.log.append("step_started", { genId: step.genId, sessionId, detail: { stepId: step.stepId } });
    return step;
  }

  /** Transition 8: Mark an in-flight step as aborting and propagate cooperative AbortSignal. */
  abortStep(stepId: number): void {
    const exists = this.steps.find(s => s.stepId === stepId && s.status === "running");
    if (!exists) {
      throw new KeelBoundaryError(`abortStep rejected: step ${stepId} is not running`);
    }
    this.steps = markStepAborting(this.steps, stepId);
    const inv = this.activeInvocations.get(stepId);
    if (inv) inv.abort();
  }

  /** Transition 9: Finish an in-flight step, releasing its RCU generation pin. */
  finishStep(stepId: number): void {
    const exists = this.steps.find(s => s.stepId === stepId);
    if (!exists) {
      throw new KeelBoundaryError(`finishStep rejected: step ${stepId} not found`);
    }
    this.activeInvocations.delete(stepId);
    this.steps = removeStep(this.steps, stepId);
    this.log.append("step_finished", {
      genId: exists.genId,
      sessionId: exists.sessionId,
      detail: { stepId },
    });
  }

  /** Transition 10: RCU reclamation — terminate an eligible generation's Worker isolate. */
  async terminateGeneration(genId: number): Promise<void> {
    const g = this.gens.get(genId);
    if (!g || !canTerminateGeneration(g, this.activeGenId, this.rollbackGenId, this.swap, this.steps)) {
      throw new KeelBoundaryError(
        `terminateGeneration rejected for gen ${genId} (pinned=${countPinnedSteps(this.steps, genId)})`,
      );
    }
    if (this.useWorkers) {
      await this.workers.terminateGeneration(genId);
    }
    this.gens.set(genId, { ...g, terminated: true });
    this.log.append("gen_terminated", { genId });
  }

  /** Reclaim all generations currently eligible under `canTerminateGeneration`. */
  async reclaimEligibleGenerations(): Promise<number[]> {
    const reclaimed: number[] = [];
    for (const [gid, g] of [...this.gens.entries()]) {
      if (canTerminateGeneration(g, this.activeGenId, this.rollbackGenId, this.swap, this.steps)) {
        await this.terminateGeneration(gid);
        reclaimed.push(gid);
      }
    }
    return reclaimed;
  }

  // --- High-Level Pinned Execution & Self-Evolution Pipeline ---

  /**
   * Execute a symbolic export inside the currently active generation, pinned via RCU.
   * Returns both the step metadata and the promise so callers can interleave concurrent
   * generation swaps while this step remains safely pinned to its starting generation.
   */
  launchPinnedStep<T = unknown>(
    sessionId: number,
    target: { moduleId: string; exportName: string },
    payload: unknown,
    timeoutMs?: number,
  ): { step: InFlightStep; abort: () => void; promise: Promise<SymbolicCallOutcome<T>> } {
    const step = this.startStep(sessionId);
    const inv = this.workers.invoke<T>(step.genId, {
      moduleId: target.moduleId,
      exportName: target.exportName,
      payload,
      sessionId,
      timeoutMs,
    });
    this.activeInvocations.set(step.stepId, inv as ActiveInvocation<unknown>);

    const promise = inv.promise.finally(() => {
      // Only finish if not already finished externally
      if (this.steps.some(s => s.stepId === step.stepId)) {
        this.finishStep(step.stepId);
      }
    });

    return {
      step,
      abort: () => {
        if (this.steps.some(s => s.stepId === step.stepId && s.status === "running")) {
          this.abortStep(step.stepId);
        }
      },
      promise,
    };
  }

  /** Invoke a symbolic export directly against a specific generation (used in shadow testing). */
  async invokeInGeneration<T = unknown>(
    genId: number,
    sessionId: number,
    target: { moduleId: string; exportName: string },
    payload: unknown,
    timeoutMs?: number,
  ): Promise<SymbolicCallOutcome<T>> {
    const inv = this.workers.invoke<T>(genId, {
      moduleId: target.moduleId,
      exportName: target.exportName,
      payload,
      sessionId,
      timeoutMs,
    });
    return inv.promise;
  }

  /**
   * Full self-modification pipeline:
   *  1. Monotone capability check + referential well-formedness check (`stageGeneration`)
   *  2. Spawn isolated shadow Worker (`beginShadow`)
   *  3. Run shadow replay / health verification under isolated cloned state cells & timeout
   *  4. On pass: atomically flip `activeGenId` (`commitGeneration`) + reclaim old drained gens
   *  5. On fail: abort swap + hard-terminate shadow Worker (`worker.terminate()`), leaving live gen untouched!
   */
  async proposeAndEvolve(params: {
    proposerCaps: Set<string>;
    blueprint: GenerationBlueprint;
    shadowTest?: (vessel: Vessel, candidateGenId: number) => Promise<{ ok: boolean; error?: string }>;
  }): Promise<EvolutionOutcome> {
    const mods = toModuleSpecs(params.blueprint);
    const capsSafe = generationCapsSafe(params.proposerCaps, mods, PROPOSE_CAP, ROOT_CAP);
    if (!capsSafe) {
      return {
        ok: false,
        stage: "rejected_caps",
        reason: "Capability non-escalation check failed (unheld capability or rootCap requested)",
      };
    }
    const wellFormed = generationWellFormed(
      mods,
      params.blueprint.protocols,
      params.blueprint.contributions,
    );
    if (!wellFormed) {
      return {
        ok: false,
        stage: "rejected_wellformed",
        reason: "Generation referential well-formedness check failed",
      };
    }

    let candId: number;
    try {
      candId = this.stageGeneration({
        proposerCaps: params.proposerCaps,
        blueprint: params.blueprint,
      });
    } catch (err) {
      return {
        ok: false,
        stage: "rejected_wellformed",
        reason: err instanceof Error ? err.message : String(err),
      };
    }

    this.beginShadow(candId);

    if (this.useWorkers) {
      const boot = await this.workers.spawnGeneration(candId, params.blueprint, {
        isShadow: true,
        bootTimeoutMs: this.shadowTimeoutMs,
      });
      if (!boot.ok) {
        this.abortSwap();
        await this.terminateGeneration(candId);
        return { ok: false, genId: candId, stage: "boot_failed", reason: boot.error };
      }
    }

    const runner = params.shadowTest ?? this.shadowRunner;
    if (runner) {
      const shadowRes = await runner(this, candId);
      if (!shadowRes.ok) {
        this.abortSwap();
        await this.terminateGeneration(candId);
        return {
          ok: false,
          genId: candId,
          stage: "shadow_failed",
          reason: shadowRes.error ?? "Shadow verification failed",
        };
      }
    }

    this.markShadowPassed(candId);
    this.commitGeneration(candId);
    await this.reclaimEligibleGenerations();
    return { ok: true, genId: candId, stage: "committed" };
  }

  async shutdown(): Promise<void> {
    await this.workers.terminateAll();
  }

  // --- Host Capability Membrane (enforces Dafny-verified `canAuthorize` on every Worker call) ---

  private async handleCapCall(
    genId: number,
    isShadow: boolean,
    req: HostCapCall,
  ): Promise<HostCapReply> {
    const bp = this.blueprints.get(genId);
    if (!bp) return { callId: req.callId, ok: false, error: `Unknown generation ${genId}` };
    const mod = bp.modules.find(m => m.id === req.moduleId);
    if (!mod) return { callId: req.callId, ok: false, error: `Unknown module ${req.moduleId}` };
    const callerCaps = new Set(mod.caps);

    const requireCap = (cap: string): string | null => {
      if (!canAuthorize(callerCaps, cap)) {
        return `Capability denied: module "${req.moduleId}" lacks "${cap}"`;
      }
      return null;
    };

    try {
      switch (req.op) {
        case "cell.get": {
          const denied = requireCap("cap:state-read");
          if (denied) return { callId: req.callId, ok: false, error: denied };
          const sessionId = Number(req.args.sessionId);
          const cellName = String(req.args.cellName);
          if (isShadow) {
            const map = this.shadowCells.get(genId);
            const val = map?.get(`${sessionId}:${cellName}`);
            return { callId: req.callId, ok: true, value: val === undefined ? null : structuredClone(val) };
          }
          const val = this.log.readCell(sessionId, cellName);
          return { callId: req.callId, ok: true, value: val === undefined ? null : val };
        }

        case "cell.set": {
          const denied = requireCap("cap:state-write");
          if (denied) return { callId: req.callId, ok: false, error: denied };
          const sessionId = Number(req.args.sessionId);
          const cellName = String(req.args.cellName);
          if (isShadow) {
            const map = this.shadowCells.get(genId);
            map?.set(`${sessionId}:${cellName}`, structuredClone(req.args.value));
            return { callId: req.callId, ok: true, value: true };
          }
          this.log.writeCell(sessionId, cellName, req.args.value, genId);
          return { callId: req.callId, ok: true, value: true };
        }

        case "note.read": {
          const denied = requireCap("cap:fs-read");
          if (denied) return { callId: req.callId, ok: false, error: denied };
          const path = String(req.args.path);
          return { callId: req.callId, ok: true, value: this.notes.get(path) ?? null };
        }

        case "note.write": {
          const denied = requireCap("cap:fs-write");
          if (denied) return { callId: req.callId, ok: false, error: denied };
          if (isShadow) {
            return { callId: req.callId, ok: false, error: "External writes blocked in shadow mode" };
          }
          this.notes.set(String(req.args.path), String(req.args.content));
          return { callId: req.callId, ok: true, value: true };
        }

        case "protocol.list": {
          return { callId: req.callId, ok: true, value: this.introspectProtocols(genId) };
        }

        case "protocol.resolve": {
          const protocolId = String(req.args.protocolId);
          const contribs = this.resolveProtocol(protocolId, genId);
          return { callId: req.callId, ok: true, value: contribs };
        }

        case "protocol.invoke": {
          const protocolId = String(req.args.protocolId);
          const contribId = req.args.contribId ? String(req.args.contribId) : undefined;
          const sessionId = Number(req.args.sessionId ?? 1);
          const contribs = this.resolveProtocol(protocolId, genId);
          const chosen = contribId
            ? contribs.find(c => c.id === contribId)
            : contribs[0];
          if (!chosen) {
            return { callId: req.callId, ok: false, error: `No contributor for protocol "${protocolId}"` };
          }
          const outcome = await this.invokeInGeneration(
            genId,
            sessionId,
            { moduleId: chosen.target.moduleId, exportName: chosen.target.exportName },
            req.args.payload,
            isShadow ? this.shadowTimeoutMs : undefined,
          );
          if (!outcome.ok) {
            return { callId: req.callId, ok: false, error: outcome.error };
          }
          return { callId: req.callId, ok: true, value: outcome.value };
        }

        case "evolve.propose": {
          const denied = requireCap(PROPOSE_CAP);
          if (denied) return { callId: req.callId, ok: false, error: denied };
          if (isShadow) {
            return { callId: req.callId, ok: false, error: "Nested evolution blocked in shadow mode" };
          }
          const blueprint = req.args.blueprint as GenerationBlueprint;
          const outcome = await this.proposeAndEvolve({
            proposerCaps: callerCaps,
            blueprint,
          });
          return { callId: req.callId, ok: true, value: outcome };
        }

        default:
          return { callId: req.callId, ok: false, error: `Unknown capability op "${req.op}"` };
      }
    } catch (err) {
      return {
        callId: req.callId,
        ok: false,
        error: err instanceof Error ? err.message : String(err),
      };
    }
  }
}
