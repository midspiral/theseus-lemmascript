import {
  canAbortSwap,
  canApplyLiveEffect,
  canAuthorize,
  canBeginShadow,
  canBeginTerminateGeneration,
  canCommitGeneration,
  canCompleteTerminateGeneration,
  canProposeCaps,
  canRollback,
  canSpawnChildInvocation,
  canStageGeneration,
  canStartStep,
  canUseAsRollbackAnchor,
  childEffectMode,
  countAuthorizedLiveInvocation,
  countPinnedSteps,
  countSessionSteps,
  fenceGenerationInvocations,
  fenceInvocationSubtree,
  fenceStepInvocations,
  markStepAborting,
  nextRollbackAnchor,
  removeStep,
  type EffectMode,
  type GenRecord,
  type InFlightStep,
  type InvocationRecord,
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
import {
  DEFAULT_ABORT_GRACE_MS,
  WorkerThreadRuntime,
  type ActiveInvocation,
  type HostCapContext,
} from "./worker-driver.ts";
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

export interface ShadowCheckSpec {
  sessionId?: number;
  probeMessage?: string;
  expectHookPrefix?: string;
  expectNoHookPrefix?: string;
  maxTranscriptLen?: number;
}

export interface EvolutionOutcome {
  ok: boolean;
  genId?: number;
  stage:
    | "aborted"
    | "rejected_stale"
    | "rejected_caps"
    | "rejected_wellformed"
    | "boot_failed"
    | "shadow_failed"
    | "committed";
  reason?: string;
  shadowReport?: Record<string, unknown>;
}

export interface VesselOptions {
  logPath?: string;
  /** Initial virtual notes store accessible via `cap:fs-read` / `cap:fs-write`. */
  initialNotes?: Record<string, string>;
  /** When true, workers are spawned for generations (disable for pure kernel MBT without workers). */
  useWorkers?: boolean;
  /** Optional host shadow test runner ALWAYS invoked during `proposeAndEvolve` (cannot be bypassed by agent `shadowCheck`). */
  shadowRunner?: (vessel: Vessel, candidateGenId: number) => Promise<{ ok: boolean; error?: string }>;
  /** Default shadow invocation timeout in ms (catches infinite loops in self-authored plugins). */
  shadowTimeoutMs?: number;
  /** Worker Thread startup/boot timeout in ms (kept independent from `shadowTimeoutMs`). */
  bootTimeoutMs?: number;
  /** Grace period (ms) for cooperative Worker cleanup after abort/timeout before forced settlement (default 300ms). */
  abortGraceMs?: number;
  /** Keep settled InvocationRecords in memory for spec-level MBT state projection (default false: O(active) memory). */
  retainInvocationHistory?: boolean;
}

interface QueuedSessionTurn {
  aborted: boolean;
  start(): void;
  cancel(reason: string): void;
}

function toModuleSpecs(blueprint: GenerationBlueprint): ModuleSpec[] {
  return blueprint.modules.map(m => ({
    id: m.id,
    version: m.version,
    caps: new Set(m.caps),
  }));
}

/** Race an async operation against an AbortSignal so hung shadow runners cannot wedge `swap`. */
async function raceWithAbort<T>(
  promise: Promise<T>,
  signal?: AbortSignal,
): Promise<{ aborted: true } | { aborted: false; value: T }> {
  if (!signal) {
    return { aborted: false, value: await promise };
  }
  if (signal.aborted) {
    promise.catch(() => {});
    return { aborted: true };
  }
  let onAbort!: () => void;
  const abortPromise = new Promise<{ aborted: true }>((resolve) => {
    onAbort = () => resolve({ aborted: true });
    signal.addEventListener("abort", onAbort, { once: true });
  });
  try {
    const wrapped = promise.then((value) => ({ aborted: false as const, value }));
    const result = await Promise.race([wrapped, abortPromise]);
    if (result.aborted) {
      promise.catch(() => {});
    }
    return result;
  } finally {
    signal.removeEventListener("abort", onAbort);
  }
}

/**
 * Protected Control Plane ("Vessel") of Theseus.
 *
 * All safety-critical state transitions flow through the LemmaScript-verified
 * predicates in `src/kernel/keel.ts` and `src/kernel/protocols.ts`.
 * - Split-phase reclamation marks `reclaiming = true` synchronously BEFORE `await worker.terminate()`,
 *   closing the async rollback-vs-reclamation race.
 * - Same-session exclusion (`canStartStep`) guarantees at most one active step per session across
 *   all generations, with per-session FIFO serialization in `launchPinnedStep` so unrelated sessions
 *   still make concurrent progress across generations.
 * - Session state lives in `DurableVoyageLog` (outside worker heaps), and plugin code executes
 *   in isolated Node Worker Threads via `WorkerThreadRuntime`.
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
  private invs: InvocationRecord[] = [];
  private nextStepId = 1;
  private nextInvokeId = 1;
  private stepRootInvokeId = new Map<number, number>();
  private isShutDown = false;

  private activeInvocations = new Map<number, ActiveInvocation<unknown>>();
  private sessionQueues = new Map<number, QueuedSessionTurn[]>();
  private shadowCells = new Map<number, Map<string, unknown>>();
  private readonly useWorkers: boolean;
  private readonly shadowRunner?: VesselOptions["shadowRunner"];
  private readonly shadowTimeoutMs: number;
  private readonly bootTimeoutMs: number;
  private readonly abortGraceMs: number;
  private readonly retainInvocationHistory: boolean;

  constructor(bootstrapBlueprint: GenerationBlueprint, options: VesselOptions = {}) {
    this.log = new DurableVoyageLog(options.logPath);
    this.notes = new Map(Object.entries(options.initialNotes ?? {}));
    this.useWorkers = options.useWorkers ?? true;
    this.shadowRunner = options.shadowRunner;
    this.shadowTimeoutMs = options.shadowTimeoutMs ?? 1500;
    this.bootTimeoutMs = options.bootTimeoutMs ?? 5000;
    this.abortGraceMs = options.abortGraceMs ?? DEFAULT_ABORT_GRACE_MS;
    this.retainInvocationHistory = options.retainInvocationHistory ?? false;
    this.workers = new WorkerThreadRuntime(
      (ctx, req) => this.handleCapCall(ctx, req),
      {
        abortGraceMs: this.abortGraceMs,
        lifecycle: {
          onRegisterInvocation: (p) => this.registerInvocationRecord(p),
          onFenceTree: (id) => this.fenceInvocationTreeRecords(id),
          onSettleInvocation: (id) => this.settleInvocationRecord(id),
        },
      },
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
      reclaiming: false,
      terminated: false,
    };
    this.gens.set(0, gen0);
    this.blueprints.set(0, structuredClone(bootstrapBlueprint));
  }

  /** Boot the bootstrap generation (gen 0) Worker Thread. */
  async boot(): Promise<void> {
    if (!this.useWorkers) return;
    const bp0 = this.blueprints.get(0)!;
    const res = await this.workers.spawnGeneration(0, bp0, {
      isShadow: false,
      bootTimeoutMs: this.bootTimeoutMs,
    });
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

  getNextInvokeId(): number {
    return this.nextInvokeId;
  }

  getInvocations(): InvocationRecord[] {
    return this.invs.map(iv => ({ ...iv, ancestors: new Set(iv.ancestors) }));
  }

  getStepRootInvokeId(stepId: number): number | undefined {
    return this.stepRootInvokeId.get(stepId);
  }

  // --- Verified Invocation-Tree Control Plane (1-to-1 with keel.ts & specs/effects.qnt) ---

  private registerInvocationRecord(params: {
    genId: number;
    parentInvokeId?: number;
    stepId?: number;
    explicitInvokeId?: number;
    isShadowSlot: boolean;
  }): { ok: true; invokeId: number; mode: EffectMode } | { ok: false; error: string } {
    const gen = this.gens.get(params.genId);
    if (!gen || gen.reclaiming || gen.terminated) {
      return { ok: false, error: `Generation ${params.genId} is not live` };
    }

    if (params.explicitInvokeId !== undefined) {
      const existing = this.invs.find(iv => iv.invokeId === params.explicitInvokeId);
      if (!existing || !existing.active || existing.fenced || existing.genId !== params.genId) {
        return {
          ok: false,
          error: `Invocation ${params.explicitInvokeId} is already fenced/inactive`,
        };
      }
      return { ok: true, invokeId: existing.invokeId, mode: existing.mode };
    }

    if (params.parentInvokeId !== undefined) {
      const parent = this.invs.find(iv => iv.invokeId === params.parentInvokeId);
      if (!parent || !canSpawnChildInvocation(parent, gen, this.steps)) {
        return {
          ok: false,
          error: "Parent invocation is not authorized to spawn child invocation",
        };
      }
      const mode = childEffectMode(parent.mode, gen.committed);
      const invokeId = this.nextInvokeId++;
      const ancestors = new Set(parent.ancestors);
      ancestors.add(invokeId);
      const rec: InvocationRecord = {
        invokeId,
        parentId: parent.invokeId,
        stepId: parent.stepId,
        genId: params.genId,
        mode,
        ancestors,
        active: true,
        fenced: false,
      };
      this.invs = [...this.invs, rec];
      return { ok: true, invokeId, mode };
    }

    const mode = childEffectMode(params.isShadowSlot ? "shadow" : "live", gen.committed);
    const invokeId = this.nextInvokeId++;
    const rec: InvocationRecord = {
      invokeId,
      parentId: -1,
      stepId: params.stepId ?? -1,
      genId: params.genId,
      mode,
      ancestors: new Set([invokeId]),
      active: true,
      fenced: false,
    };
    this.invs = [...this.invs, rec];
    return { ok: true, invokeId, mode };
  }

  private fenceInvocationTreeRecords(rootId: number): void {
    this.invs = this.invs.map(iv =>
      iv.invokeId === rootId || iv.ancestors.has(rootId)
        ? { ...iv, fenced: true }
        : iv,
    );
  }

  private settleInvocationRecord(rootId: number): void {
    this.invs = fenceInvocationSubtree(this.invs, rootId);
    if (!this.retainInvocationHistory) {
      this.invs = this.invs.filter(iv => iv.active);
    }
  }

  /** Check whether `invokeId` is currently authorized to perform a live host effect via verified `canApplyLiveEffect`. */
  canInvocationApplyLiveEffect(invokeId: number): boolean {
    const inv = this.invs.find(iv => iv.invokeId === invokeId);
    if (!inv) return false;
    const gen = this.gens.get(inv.genId);
    if (!gen) return false;
    return canApplyLiveEffect(inv, gen, this.steps);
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
    baseGenId?: number;
    originInvokeId?: number;
    requestedCapsUnion?: Set<string>;
    blueprint?: GenerationBlueprint;
    wellFormedOverride?: boolean;
    allowRootProposer?: boolean;
  }): number {
    const originInvokeId = params.originInvokeId ?? -1;
    const originInv =
      originInvokeId >= 0
        ? this.invs.find(iv => iv.invokeId === originInvokeId)
        : undefined;
    if (
      originInvokeId >= 0 &&
      originInv &&
      params.baseGenId !== undefined &&
      params.baseGenId !== originInv.genId
    ) {
      throw new KeelBoundaryError(
        `stageGeneration rejected: originInvokeId=${originInvokeId} belongs to gen ${originInv.genId}, not baseGenId=${params.baseGenId}`,
      );
    }
    const baseGenId =
      params.baseGenId ?? (originInv ? originInv.genId : this.activeGenId);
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

    if (
      !canStageGeneration(
        this.swap,
        baseGenId,
        this.activeGenId,
        originInvokeId,
        this.invs,
        this.steps,
        proposerAllowed,
        wellFormed,
        capsSafe,
      )
    ) {
      throw new KeelBoundaryError(
        `stageGeneration rejected: swap=${this.swap.tag}, baseGenId=${baseGenId}, activeGenId=${this.activeGenId}, originInvokeId=${originInvokeId}, proposerAllowed=${proposerAllowed}, wellFormed=${wellFormed}, capsSafe=${capsSafe}`,
      );
    }

    const genId = this.nextGenId++;
    const rec: GenRecord = {
      genId,
      parentId: baseGenId,
      wellFormed,
      capsSafe,
      shadowPassed: false,
      committed: false,
      reclaiming: false,
      terminated: false,
    };
    this.gens.set(genId, rec);
    if (params.blueprint) {
      this.blueprints.set(genId, structuredClone(params.blueprint));
    }
    this.swap = { tag: "staged", candidateId: genId, originInvokeId };
    this.log.append("gen_staged", { genId });
    return genId;
  }

  /** Transition 2: Enter shadow replay / verification phase for staged candidate. */
  beginShadow(candidateId: number): void {
    if (!canBeginShadow(this.swap, candidateId) || this.swap.tag !== "staged") {
      throw new KeelBoundaryError(`beginShadow rejected for candidate ${candidateId}`);
    }
    this.swap = { tag: "shadow", candidateId, originInvokeId: this.swap.originInvokeId };
    this.shadowCells.set(candidateId, this.log.cloneCellsForShadow());
  }

  /** Transition 3: Mark shadow verification passed for the active shadow candidate. */
  markShadowPassed(candidateId: number): void {
    if (this.swap.tag !== "shadow" || this.swap.candidateId !== candidateId) {
      throw new KeelBoundaryError(`markShadowPassed rejected for candidate ${candidateId}`);
    }
    const cand = this.gens.get(candidateId);
    if (!cand || cand.reclaiming || cand.terminated || cand.shadowPassed) {
      throw new KeelBoundaryError(`markShadowPassed invalid candidate state for ${candidateId}`);
    }
    this.gens.set(candidateId, { ...cand, shadowPassed: true });
    this.log.append("gen_shadow_passed", { genId: candidateId });
  }

  /** Transition 4: Atomically commit the shadow-verified candidate (starts 2-version RCU coexistence). */
  commitGeneration(candidateId: number): void {
    const cand = this.gens.get(candidateId);
    if (!cand || !canCommitGeneration(this.swap, cand, this.invs, this.steps)) {
      throw new KeelBoundaryError(`commitGeneration rejected for candidate ${candidateId}`);
    }
    // Fence all shadow invocations on `candidateId` via verified kernel predicate before promotion.
    this.invs = fenceGenerationInvocations(this.invs, candidateId);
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
    this.invs = fenceGenerationInvocations(this.invs, candId);
    if (this.useWorkers) {
      this.workers.cancelGenerationInvocations(candId, "Swap aborted");
    }
    this.shadowCells.delete(candId);
    this.swap = { tag: "idle" };
    this.log.append("gen_aborted", { genId: candId });
  }

  /**
   * Transition 6: Unbrickable rollback to the live rollback anchor (`rollbackGenId`).
   * Uses Dafny-verified `canUseAsRollbackAnchor` so any parent currently undergoing async
   * reclamation (`reclaiming === true`) is excluded and falls back to Bootstrap Keel Gen 0.
   */
  rollbackGeneration(targetId = this.rollbackGenId): void {
    const activeGen = this.gens.get(this.activeGenId);
    const targetGen = this.gens.get(targetId);
    if (!activeGen || !targetGen || !canRollback(this.swap, activeGen, targetGen, this.rollbackGenId)) {
      throw new KeelBoundaryError(
        `rollbackGeneration rejected: active=${this.activeGenId}, target=${targetId}, rollbackAnchor=${this.rollbackGenId}`,
      );
    }
    const parent = this.gens.get(targetGen.parentId);
    const parentUsable = !!parent && canUseAsRollbackAnchor(parent);
    const nextRb = nextRollbackAnchor(targetGen, parentUsable);
    this.activeGenId = targetId;
    this.rollbackGenId = nextRb;
    this.swap = { tag: "idle" };
    this.log.append("gen_rolled_back", {
      genId: targetId,
      detail: { fromGenId: activeGen.genId, nextRollbackAnchor: nextRb },
    });
  }

  /**
   * Transition 7: Start an effect step pinned to `activeGenId` (RCU read-side).
   * Enforces verified `canStartStep` (including same-session exclusion across generations).
   */
  startStep(sessionId: number): InFlightStep {
    const activeGen = this.gens.get(this.activeGenId);
    if (!activeGen || !canStartStep(activeGen, this.steps, sessionId)) {
      throw new KeelBoundaryError(
        `startStep rejected on gen ${this.activeGenId} for session ${sessionId} (activeInSession=${countSessionSteps(this.steps, sessionId)})`,
      );
    }
    const step: InFlightStep = {
      stepId: this.nextStepId++,
      sessionId,
      genId: this.activeGenId,
      status: "running",
    };
    const rootInvokeId = this.nextInvokeId++;
    const rootInv: InvocationRecord = {
      invokeId: rootInvokeId,
      parentId: -1,
      stepId: step.stepId,
      genId: step.genId,
      mode: "live",
      ancestors: new Set([rootInvokeId]),
      active: true,
      fenced: false,
    };
    this.steps = [...this.steps, step];
    this.invs = [...this.invs, rootInv];
    this.stepRootInvokeId.set(step.stepId, rootInvokeId);
    this.log.append("step_started", { genId: step.genId, sessionId, detail: { stepId: step.stepId } });
    return step;
  }

  /** Transition 8: Mark an in-flight step as aborting, fence its invocations, and propagate cooperative AbortSignal. */
  abortStep(stepId: number): void {
    const exists = this.steps.find(s => s.stepId === stepId && s.status === "running");
    if (!exists) {
      throw new KeelBoundaryError(`abortStep rejected: step ${stepId} is not running`);
    }
    this.steps = markStepAborting(this.steps, stepId);
    this.invs = fenceStepInvocations(this.invs, stepId);
    const inv = this.activeInvocations.get(stepId);
    if (inv) {
      inv.abort();
    } else if (this.useWorkers) {
      const rootInvokeId = this.stepRootInvokeId.get(stepId);
      if (rootInvokeId !== undefined) {
        this.workers.cancelInvocationTree(rootInvokeId, "Step aborted");
      }
    }
  }

  /** Transition 9: Finish an in-flight step, fencing its invocation subtree, releasing its pin, and waking queued turns. */
  finishStep(stepId: number): void {
    const exists = this.steps.find(s => s.stepId === stepId);
    if (!exists) {
      throw new KeelBoundaryError(`finishStep rejected: step ${stepId} not found`);
    }
    this.activeInvocations.delete(stepId);
    this.steps = removeStep(this.steps, stepId);
    const rootInvokeId = this.stepRootInvokeId.get(stepId);
    this.stepRootInvokeId.delete(stepId);
    if (rootInvokeId !== undefined) {
      this.settleInvocationRecord(rootInvokeId);
      if (this.useWorkers) {
        this.workers.cancelInvocationTree(rootInvokeId, "Step finished");
      }
    }
    this.log.append("step_finished", {
      genId: exists.genId,
      sessionId: exists.sessionId,
      detail: { stepId },
    });
    this.drainSessionQueue(exists.sessionId);
  }

  /**
   * Transition 10 (Phase 1 — synchronous): Reserve a generation for RCU reclamation (`reclaiming = true`).
   * Executes synchronously before any `await` so overlapping rollbacks cannot select this generation.
   */
  beginTerminateGeneration(genId: number): void {
    const g = this.gens.get(genId);
    if (
      !g ||
      !canBeginTerminateGeneration(g, this.activeGenId, this.rollbackGenId, this.swap, this.steps)
    ) {
      throw new KeelBoundaryError(
        `beginTerminateGeneration rejected for gen ${genId} (pinned=${countPinnedSteps(this.steps, genId)})`,
      );
    }
    this.gens.set(genId, { ...g, reclaiming: true });
    this.log.append("gen_reclaiming", { genId });
  }

  /** Transition 11 (Phase 2 — async completion): Mark a reclaiming generation fully terminated. */
  completeTerminateGeneration(genId: number): void {
    const g = this.gens.get(genId);
    if (!g || !canCompleteTerminateGeneration(g)) {
      throw new KeelBoundaryError(`completeTerminateGeneration rejected for gen ${genId}`);
    }
    this.gens.set(genId, { ...g, reclaiming: false, terminated: true });
    this.log.append("gen_terminated", { genId });
  }

  /**
   * Split-phase RCU reclamation:
   *  1. Synchronously marks `genId` as `reclaiming = true` via `beginTerminateGeneration`
   *     BEFORE awaiting Worker Thread shutdown.
   *  2. Awaits `worker.terminate()`.
   *  3. Marks `reclaiming = false, terminated = true` via `completeTerminateGeneration`.
   */
  async terminateGeneration(genId: number): Promise<void> {
    this.beginTerminateGeneration(genId);
    try {
      if (this.useWorkers) {
        await this.workers.terminateGeneration(genId);
      }
    } finally {
      const cur = this.gens.get(genId);
      if (cur && canCompleteTerminateGeneration(cur)) {
        this.completeTerminateGeneration(genId);
      }
    }
  }

  /** Reclaim all generations currently eligible under `canBeginTerminateGeneration`. */
  async reclaimEligibleGenerations(): Promise<number[]> {
    const reclaimed: number[] = [];
    for (const gid of [...this.gens.keys()]) {
      const g = this.gens.get(gid);
      if (
        g &&
        canBeginTerminateGeneration(g, this.activeGenId, this.rollbackGenId, this.swap, this.steps)
      ) {
        await this.terminateGeneration(gid);
        reclaimed.push(gid);
      }
    }
    return reclaimed;
  }

  // --- High-Level Pinned Execution (Per-Session Serialized, Cross-Session Concurrent) ---

  private drainSessionQueue(sessionId: number): void {
    if (this.isShutDown) return;
    if (countSessionSteps(this.steps, sessionId) > 0) return;
    const queue = this.sessionQueues.get(sessionId);
    if (!queue || queue.length === 0) return;
    while (queue.length > 0) {
      const next = queue.shift()!;
      if (!next.aborted) {
        next.start();
        break;
      }
    }
    if (queue.length === 0) {
      this.sessionQueues.delete(sessionId);
    }
  }

  /**
   * Execute a symbolic export inside the currently active generation, pinned via RCU.
   *
   * Same-session concurrency policy:
   * - Enforces verified `SessionExclusionInv` (`countSessionSteps(steps, sessionId) <= 1`).
   * - If `sessionId` is idle, pins and starts **synchronously** on `activeGenId`.
   * - If `sessionId` already has an in-flight step, queues FIFO for `sessionId` and pins
   *   to the latest `activeGenId` once the prior step finishes — so unrelated sessions keep
   *   executing concurrently across generations without losing or clobbering transcript turns.
   */
  launchPinnedStep<T = unknown>(
    sessionId: number,
    target: { moduleId: string; exportName: string },
    payload: unknown,
    timeoutMs?: number,
  ): { step: InFlightStep; abort: () => void; promise: Promise<SymbolicCallOutcome<T>> } {
    const queue = this.sessionQueues.get(sessionId);
    const canRunImmediately =
      !this.isShutDown &&
      countSessionSteps(this.steps, sessionId) === 0 &&
      (!queue || queue.length === 0);

    const runNow = (
      handle: InFlightStep,
      resolveOuter: (out: SymbolicCallOutcome<T>) => void,
    ) => {
      let realStep: InFlightStep;
      try {
        realStep = this.startStep(sessionId);
      } catch (err) {
        resolveOuter({
          ok: false,
          error: err instanceof Error ? err.message : String(err),
        });
        return;
      }
      handle.stepId = realStep.stepId;
      handle.genId = realStep.genId;
      handle.status = realStep.status;

      const rootInvokeId = this.stepRootInvokeId.get(realStep.stepId);
      const inv = this.workers.invoke<T>(realStep.genId, {
        moduleId: target.moduleId,
        exportName: target.exportName,
        payload,
        sessionId,
        timeoutMs,
        stepId: realStep.stepId,
        explicitInvokeId: rootInvokeId,
      });
      this.activeInvocations.set(realStep.stepId, inv as ActiveInvocation<unknown>);

      inv.promise.then(
        (outcome) => {
          if (this.steps.some(s => s.stepId === realStep.stepId)) {
            this.finishStep(realStep.stepId);
          }
          resolveOuter(outcome);
        },
        (err) => {
          if (this.steps.some(s => s.stepId === realStep.stepId)) {
            this.finishStep(realStep.stepId);
          }
          resolveOuter({
            ok: false,
            error: err instanceof Error ? err.message : String(err),
          });
        },
      );
    };

    if (canRunImmediately) {
      const handle: InFlightStep = {
        stepId: -1,
        sessionId,
        genId: this.activeGenId,
        status: "running",
      };
      let resolveOuter!: (out: SymbolicCallOutcome<T>) => void;
      const promise = new Promise<SymbolicCallOutcome<T>>((resolve) => {
        resolveOuter = resolve;
      });
      runNow(handle, resolveOuter);
      return {
        step: handle,
        abort: () => {
          if (this.steps.some(s => s.stepId === handle.stepId && s.status === "running")) {
            this.abortStep(handle.stepId);
          }
        },
        promise,
      };
    }

    // Session busy: enqueue FIFO so same-session turns serialize cleanly across generation swaps
    const handle: InFlightStep = {
      stepId: -1,
      sessionId,
      genId: this.activeGenId,
      status: "running",
    };
    let resolveOuter!: (out: SymbolicCallOutcome<T>) => void;
    const promise = new Promise<SymbolicCallOutcome<T>>((resolve) => {
      resolveOuter = resolve;
    });

    if (this.isShutDown) {
      resolveOuter({ ok: false, aborted: true, error: "Vessel shut down" });
      return { step: handle, abort: () => {}, promise };
    }

    const entry: QueuedSessionTurn = {
      aborted: false,
      start: () => runNow(handle, resolveOuter),
      cancel: (reason: string) => {
        if (entry.aborted) return;
        entry.aborted = true;
        handle.status = "aborting";
        resolveOuter({ ok: false, aborted: true, error: reason });
      },
    };

    let list = this.sessionQueues.get(sessionId);
    if (!list) {
      list = [];
      this.sessionQueues.set(sessionId, list);
    }
    list.push(entry);

    return {
      step: handle,
      abort: () => {
        if (handle.stepId < 0) {
          entry.cancel("Step aborted before start");
          return;
        }
        if (this.steps.some(s => s.stepId === handle.stepId && s.status === "running")) {
          this.abortStep(handle.stepId);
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
    parentInvokeId?: number,
  ): Promise<SymbolicCallOutcome<T>> {
    const inv = this.workers.invoke<T>(genId, {
      moduleId: target.moduleId,
      exportName: target.exportName,
      payload,
      sessionId,
      timeoutMs,
      parentInvokeId,
    });
    return inv.promise;
  }

  /** Run a declarative shadow check against cloned live session cells inside `candidateGenId`. */
  private async runShadowCheck(
    candidateGenId: number,
    check: ShadowCheckSpec,
    abortSignal?: AbortSignal,
  ): Promise<{ ok: boolean; error?: string; report?: Record<string, unknown> }> {
    if (abortSignal?.aborted) {
      return { ok: false, error: "Proposal aborted before shadow check" };
    }
    const sessionId = check.sessionId ?? 1;
    const probeMessage = check.probeMessage ?? "shadow-replay-check";
    const inv = this.workers.invoke<{
      reply: string;
      genId: number;
      transcriptLen: number;
      hookTrace: string[];
    }>(candidateGenId, {
      moduleId: "core-agent",
      exportName: "runTurn",
      payload: { sessionId, userMessage: probeMessage },
      sessionId,
      timeoutMs: this.shadowTimeoutMs,
    });
    const onAbort = () => inv.abort("Proposal aborted during shadow check");
    abortSignal?.addEventListener("abort", onAbort, { once: true });
    let out: SymbolicCallOutcome<{
      reply: string;
      genId: number;
      transcriptLen: number;
      hookTrace: string[];
    }>;
    try {
      out = await inv.promise;
    } finally {
      abortSignal?.removeEventListener("abort", onAbort);
    }
    if (abortSignal?.aborted) {
      return { ok: false, error: "Proposal aborted during shadow check" };
    }
    if (!out.ok) {
      return { ok: false, error: out.error };
    }
    const { hookTrace, transcriptLen, reply } = out.value;
    if (check.expectHookPrefix) {
      const matched = Array.isArray(hookTrace) && hookTrace.some(h => h.startsWith(check.expectHookPrefix!));
      if (!matched) {
        return {
          ok: false,
          error: `Shadow check expected hook matching "${check.expectHookPrefix}", got ${JSON.stringify(hookTrace)}`,
        };
      }
    }
    if (check.expectNoHookPrefix) {
      const matched = Array.isArray(hookTrace) && hookTrace.some(h => h.startsWith(check.expectNoHookPrefix!));
      if (matched) {
        return {
          ok: false,
          error: `Shadow check expected NO hook matching "${check.expectNoHookPrefix}", got ${JSON.stringify(hookTrace)}`,
        };
      }
    }
    if (typeof check.maxTranscriptLen === "number" && transcriptLen > check.maxTranscriptLen) {
      return {
        ok: false,
        error: `Shadow check expected transcriptLen <= ${check.maxTranscriptLen}, got ${transcriptLen}`,
      };
    }
    return {
      ok: true,
      report: { sessionId, probeMessage, hookTrace, transcriptLen, reply },
    };
  }

  /**
   * Full self-modification pipeline:
   *  1. Monotone capability check + referential well-formedness check (`stageGeneration`)
   *  2. Spawn isolated shadow Worker (`beginShadow`)
   *  3. Run shadow replay / verification under isolated cloned state cells & timeout
   *  4. On pass: atomically flip `activeGenId` (`commitGeneration`) + reclaim old drained gens
   *  5. On fail OR throw: abort swap + hard-terminate shadow Worker (`worker.terminate()`), leaving live gen untouched!
   */
  async proposeAndEvolve(params: {
    proposerCaps: Set<string>;
    blueprint: GenerationBlueprint;
    baseGenId?: number;
    originInvokeId?: number;
    shadowTest?: (vessel: Vessel, candidateGenId: number) => Promise<{ ok: boolean; error?: string }>;
    shadowCheck?: ShadowCheckSpec;
    abortSignal?: AbortSignal;
  }): Promise<EvolutionOutcome> {
    const originInvokeId = params.originInvokeId ?? -1;
    const isOriginAborted = () =>
      Boolean(params.abortSignal?.aborted) ||
      (originInvokeId >= 0 && countAuthorizedLiveInvocation(this.invs, this.steps, originInvokeId) === 0);

    if (isOriginAborted()) {
      return {
        ok: false,
        stage: "aborted",
        reason: "Originating invocation was aborted before staging",
      };
    }

    const originInv =
      originInvokeId >= 0
        ? this.invs.find(iv => iv.invokeId === originInvokeId)
        : undefined;
    if (
      originInvokeId >= 0 &&
      originInv &&
      params.baseGenId !== undefined &&
      params.baseGenId !== originInv.genId
    ) {
      return {
        ok: false,
        stage: "rejected_stale",
        reason: `Stale proposal: origin invocation ${originInvokeId} belongs to gen ${originInv.genId}, not baseGenId ${params.baseGenId}`,
      };
    }

    const baseGenId =
      params.baseGenId ?? (originInv ? originInv.genId : this.activeGenId);
    if (baseGenId !== this.activeGenId) {
      return {
        ok: false,
        stage: "rejected_stale",
        reason: `Stale proposal: proposed from gen ${baseGenId}, but active generation is ${this.activeGenId}`,
      };
    }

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
        baseGenId,
        originInvokeId,
        blueprint: params.blueprint,
      });
    } catch (err) {
      return {
        ok: false,
        stage: isOriginAborted() ? "aborted" : "rejected_wellformed",
        reason: err instanceof Error ? err.message : String(err),
      };
    }

    const cleanupCandidate = async () => {
      if (this.swap.tag !== "idle" && this.swap.candidateId === candId) {
        this.abortSwap();
      }
      const rec = this.gens.get(candId);
      if (rec && !rec.terminated && !rec.reclaiming && this.activeGenId !== candId) {
        await this.terminateGeneration(candId);
      }
    };

    const abortedOutcome = async (when: string): Promise<EvolutionOutcome> => {
      await cleanupCandidate();
      return {
        ok: false,
        genId: candId,
        stage: "aborted",
        reason: `Originating invocation aborted ${when}; candidate ${candId} was not committed`,
      };
    };

    const onOriginAbort = () => {
      this.workers.cancelGenerationInvocations(candId, "Originating proposal invocation aborted");
    };
    params.abortSignal?.addEventListener("abort", onOriginAbort, { once: true });

    let shadowReport: Record<string, unknown> | undefined;
    try {
      this.beginShadow(candId);

      if (this.useWorkers) {
        const bootRaced = await raceWithAbort(
          this.workers.spawnGeneration(candId, params.blueprint, {
            isShadow: true,
            bootTimeoutMs: this.bootTimeoutMs,
          }),
          params.abortSignal,
        );
        if (bootRaced.aborted || params.abortSignal?.aborted) {
          return await abortedOutcome("during candidate boot");
        }
        const boot = bootRaced.value;
        if (!boot.ok) {
          await cleanupCandidate();
          return { ok: false, genId: candId, stage: "boot_failed", reason: boot.error };
        }
      }

      if (params.abortSignal?.aborted) return await abortedOutcome("before shadow verification");

      // Host shadowRunner ALWAYS runs (cannot be disabled by agent-supplied shadowCheck).
      // Each verifier runs against a fresh isolated clone of live session cells, and any
      // leftover shadow invocations are fenced immediately after each verifier finishes.
      if (this.shadowRunner) {
        this.shadowCells.set(candId, this.log.cloneCellsForShadow());
        const hostRaced = await raceWithAbort(this.shadowRunner(this, candId), params.abortSignal);
        this.workers.cancelGenerationInvocations(candId, "Host shadow verification ended");
        if (hostRaced.aborted || params.abortSignal?.aborted) {
          return await abortedOutcome("during host shadow verification");
        }
        const hostRes = hostRaced.value;
        if (!hostRes.ok) {
          await cleanupCandidate();
          return {
            ok: false,
            genId: candId,
            stage: "shadow_failed",
            reason: hostRes.error ?? "Host shadow verification failed",
          };
        }
      }

      if (params.shadowTest) {
        this.shadowCells.set(candId, this.log.cloneCellsForShadow());
        const callerRaced = await raceWithAbort(params.shadowTest(this, candId), params.abortSignal);
        this.workers.cancelGenerationInvocations(candId, "Shadow test ended");
        if (callerRaced.aborted || params.abortSignal?.aborted) {
          return await abortedOutcome("during shadow test");
        }
        const callerRes = callerRaced.value;
        if (!callerRes.ok) {
          await cleanupCandidate();
          return {
            ok: false,
            genId: candId,
            stage: "shadow_failed",
            reason: callerRes.error ?? "Shadow test failed",
          };
        }
      }

      if (params.shadowCheck) {
        this.shadowCells.set(candId, this.log.cloneCellsForShadow());
        const checkRaced = await raceWithAbort(
          this.runShadowCheck(candId, params.shadowCheck, params.abortSignal),
          params.abortSignal,
        );
        this.workers.cancelGenerationInvocations(candId, "Shadow check ended");
        if (checkRaced.aborted || params.abortSignal?.aborted) {
          return await abortedOutcome("during shadow check");
        }
        const checkRes = checkRaced.value;
        if (!checkRes.ok) {
          await cleanupCandidate();
          return {
            ok: false,
            genId: candId,
            stage: "shadow_failed",
            reason: checkRes.error ?? "Shadow check failed",
          };
        }
        shadowReport = checkRes.report;
      }

      // Final synchronous abort & kernel-authorization check right before committing.
      if (isOriginAborted()) return await abortedOutcome("before commit");

      this.markShadowPassed(candId);
      this.commitGeneration(candId);
    } catch (err) {
      await cleanupCandidate();
      if (isOriginAborted()) {
        return {
          ok: false,
          genId: candId,
          stage: "aborted",
          reason: "Originating invocation aborted during evolution",
        };
      }
      return {
        ok: false,
        genId: candId,
        stage: "shadow_failed",
        reason: err instanceof Error ? err.message : String(err),
      };
    } finally {
      params.abortSignal?.removeEventListener("abort", onOriginAbort);
    }

    await this.reclaimEligibleGenerations();
    return { ok: true, genId: candId, stage: "committed", shadowReport };
  }

  async shutdown(): Promise<void> {
    this.isShutDown = true;
    for (const queue of this.sessionQueues.values()) {
      for (const entry of queue) {
        entry.cancel("Vessel shut down");
      }
    }
    this.sessionQueues.clear();
    await this.workers.terminateAll();
  }

  // --- Host Capability Membrane (enforces Dafny-verified `canAuthorize` on every Worker call) ---

  private async handleCapCall(
    ctx: HostCapContext,
    req: HostCapCall,
  ): Promise<HostCapReply> {
    const { genId, isShadow, invokeId, signal } = ctx;
    const invRec = this.invs.find(iv => iv.invokeId === invokeId);
    if (
      signal.aborted ||
      this.workers.isInvocationFenced(invokeId) ||
      !invRec ||
      !invRec.active ||
      invRec.fenced
    ) {
      return { callId: req.callId, ok: false, error: "Capability denied: invocation is aborted/fenced" };
    }
    const genRec = this.gens.get(genId);
    const bp = this.blueprints.get(genId);
    if (!bp || !genRec) return { callId: req.callId, ok: false, error: `Unknown generation ${genId}` };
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
            if (!map) return { callId: req.callId, ok: false, error: "Shadow session cells closed" };
            const val = map.get(`${sessionId}:${cellName}`);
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
            if (!map) return { callId: req.callId, ok: false, error: "Shadow session cells closed" };
            map.set(`${sessionId}:${cellName}`, structuredClone(req.args.value));
            return { callId: req.callId, ok: true, value: true };
          }
          if (!canApplyLiveEffect(invRec, genRec, this.steps)) {
            return {
              callId: req.callId,
              ok: false,
              error: "Live effect denied by kernel guard (canApplyLiveEffect)",
            };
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
          if (!canApplyLiveEffect(invRec, genRec, this.steps)) {
            return {
              callId: req.callId,
              ok: false,
              error: "Live effect denied by kernel guard (canApplyLiveEffect)",
            };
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

        case "blueprint.get": {
          const denied = requireCap(PROPOSE_CAP);
          if (denied) return { callId: req.callId, ok: false, error: denied };
          return { callId: req.callId, ok: true, value: structuredClone(bp) };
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
            invokeId,
          );
          if (signal.aborted || this.workers.isInvocationFenced(invokeId)) {
            return { callId: req.callId, ok: false, error: "Capability denied: invocation is aborted/fenced" };
          }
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
          const shadowCheck = req.args.shadowCheck as ShadowCheckSpec | undefined;
          // Bind proposal to the authenticated proposing Worker's `genId` AND `invokeId`,
          // plus its host AbortSignal so an aborted/raced proposal can never commit.
          const outcome = await this.proposeAndEvolve({
            proposerCaps: callerCaps,
            baseGenId: genId,
            originInvokeId: invokeId,
            blueprint,
            shadowCheck,
            abortSignal: signal,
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
