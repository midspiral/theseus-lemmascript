//@ backend dafny

/**
 * Ship-of-Theseus microkernel ("keel"):
 * Generational swap lifecycle, monotone capability admission,
 * unbrickable rollback anchor, split-phase async RCU reclamation,
 * same-session step exclusion, and invocation-tree effect authorization.
 *
 * Unifying principle:
 *   Every host effect (live cell/note mutation or asynchronous generation commit)
 *   must belong to a still-authorized, non-shadow, non-fenced computation —
 *   including at the exact instant an asynchronous effect commits.
 *
 * Verified unbounded in LemmaScript (Dafny) and lowered directly into
 * `src/kernel/keel.contracts.qnt` by `lemmascript-quint`.
 */

export type SwapPhase =
  | { tag: "idle" }
  | { tag: "staged"; candidateId: number; originInvokeId: number }
  | { tag: "shadow"; candidateId: number; originInvokeId: number };

export type StepStatus = "running" | "aborting";

export type EffectMode = "live" | "shadow";

export interface InFlightStep {
  stepId: number;
  sessionId: number;
  genId: number;
  status: StepStatus;
}

export interface GenRecord {
  genId: number;
  /** Parent generation ID, or -1 for the bootstrap generation (gen 0). */
  parentId: number;
  wellFormed: boolean;
  capsSafe: boolean;
  shadowPassed: boolean;
  committed: boolean;
  /** True after control plane initiates reclamation while async Worker shutdown is still in flight. */
  reclaiming: boolean;
  terminated: boolean;
}

/**
 * Control-plane record of an active or historical Worker invocation.
 * `ancestors` stores the closed ancestor set (`{invokeId}` for roots; `parent.ancestors ∪ {invokeId}`
 * for children), making subtree fencing an exact O(1) per-record predicate for arbitrary tree depths.
 */
export interface InvocationRecord {
  invokeId: number;
  /** Parent invocation ID, or -1 for root step invocations and host shadow probes. */
  parentId: number;
  /** Owning step ID, or -1 for host-initiated shadow probes / admin calls. */
  stepId: number;
  genId: number;
  /** Frozen at invocation creation time; children of shadow invocations are always `"shadow"`. */
  mode: EffectMode;
  ancestors: Set<number>;
  active: boolean;
  fenced: boolean;
}

/** Count in-flight steps currently pinned to `genId`. */
export function countPinnedSteps(steps: InFlightStep[], genId: number): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= steps.length
  //@ ensures (\result === 0) <==> forall(i, 0 <= i && i < steps.length ==> steps[i].genId !== genId)
  if (steps.length === 0) return 0;
  return (steps[0].genId === genId ? 1 : 0) + countPinnedSteps(steps.slice(1), genId);
}

/** Count in-flight steps belonging to `sessionId`. */
export function countSessionSteps(steps: InFlightStep[], sessionId: number): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= steps.length
  //@ ensures (\result === 0) <==> forall(i, 0 <= i && i < steps.length ==> steps[i].sessionId !== sessionId)
  if (steps.length === 0) return 0;
  return (steps[0].sessionId === sessionId ? 1 : 0) + countSessionSteps(steps.slice(1), sessionId);
}

/** Count in-flight steps matching `stepId` that are still `"running"` (not aborting or finished). */
export function countRunningStep(steps: InFlightStep[], stepId: number): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= steps.length
  //@ ensures (\result === 0) <==> forall(i, 0 <= i && i < steps.length ==> (steps[i].stepId !== stepId || steps[i].status !== "running"))
  if (steps.length === 0) return 0;
  const hit = steps[0].stepId === stepId && steps[0].status === "running";
  return (hit ? 1 : 0) + countRunningStep(steps.slice(1), stepId);
}

/** Mark the step matching `stepId` as aborting without altering step pinning or identities. */
export function markStepAborting(steps: InFlightStep[], stepId: number): InFlightStep[] {
  //@ verify
  //@ ensures \result.length === steps.length
  //@ ensures forall(i, 0 <= i && i < steps.length ==> \result[i].stepId === steps[i].stepId && \result[i].sessionId === steps[i].sessionId && \result[i].genId === steps[i].genId)
  //@ ensures forall(i, 0 <= i && i < steps.length ==> \result[i].status === (steps[i].stepId === stepId ? "aborting" : steps[i].status))
  if (steps.length === 0) return [];
  const h = steps[0];
  const rest = markStepAborting(steps.slice(1), stepId);
  if (h.stepId === stepId) {
    return [{ ...h, status: "aborting" }, ...rest];
  }
  return [h, ...rest];
}

/** Remove the completed/aborted step `stepId` from the in-flight table. */
export function removeStep(steps: InFlightStep[], stepId: number): InFlightStep[] {
  //@ verify
  //@ ensures \result.length <= steps.length
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i].stepId !== stepId)
  //@ ensures forall(i, 0 <= i && i < \result.length ==> steps.includes(\result[i]))
  //@ ensures forall(i, 0 <= i && i < steps.length && steps[i].stepId !== stepId ==> \result.includes(steps[i]))
  if (steps.length === 0) return [];
  const h = steps[0];
  const rest = removeStep(steps.slice(1), stepId);
  if (h.stepId === stepId) return rest;
  return [h, ...rest];
}

// --- Invocation-Tree Lifecycle & Effect Authorization ---

/**
 * Compute frozen effect mode for a child invocation:
 * Monotone shadow discipline — a `"shadow"` parent or an uncommitted generation ALWAYS yields `"shadow"`.
 */
export function childEffectMode(parentMode: EffectMode, genCommitted: boolean): EffectMode {
  //@ verify
  //@ ensures \result === ((parentMode === "shadow" || !genCommitted) ? "shadow" : "live")
  //@ ensures parentMode === "shadow" ==> \result === "shadow"
  //@ ensures !genCommitted ==> \result === "shadow"
  if (parentMode === "shadow" || !genCommitted) return "shadow";
  return "live";
}

/**
 * Guard for spawning a nested child invocation under `parent` inside `gen`.
 * Parent must be active, unfenced, on `gen`, with a still-running step (if step-owned),
 * and `gen` must not be reclaiming or terminated.
 */
export function canSpawnChildInvocation(
  parent: InvocationRecord,
  gen: GenRecord,
  steps: InFlightStep[],
): boolean {
  //@ verify
  //@ ensures \result === (parent.active && !parent.fenced && parent.genId === gen.genId && !gen.reclaiming && !gen.terminated && (parent.stepId < 0 || countRunningStep(steps, parent.stepId) > 0))
  return (
    parent.active &&
    !parent.fenced &&
    parent.genId === gen.genId &&
    !gen.reclaiming &&
    !gen.terminated &&
    (parent.stepId < 0 || countRunningStep(steps, parent.stepId) > 0)
  );
}

/**
 * Structured-concurrency subtree fencing (used on settlement, explicit abort, and timeout):
 * Marks `rootId` inactive and fences `rootId` plus EVERY descendant whose `ancestors` contains `rootId`.
 */
export function fenceInvocationSubtree(
  invs: InvocationRecord[],
  rootId: number,
): InvocationRecord[] {
  //@ verify
  //@ ensures \result.length === invs.length
  //@ ensures forall(i, 0 <= i && i < invs.length ==> \result[i].invokeId === invs[i].invokeId && \result[i].parentId === invs[i].parentId && \result[i].stepId === invs[i].stepId && \result[i].genId === invs[i].genId && \result[i].mode === invs[i].mode && \result[i].ancestors === invs[i].ancestors)
  //@ ensures forall(i, 0 <= i && i < invs.length ==> \result[i].fenced === (invs[i].fenced || invs[i].ancestors.has(rootId) || invs[i].invokeId === rootId))
  //@ ensures forall(i, 0 <= i && i < invs.length ==> \result[i].active === (invs[i].invokeId === rootId ? false : invs[i].active))
  if (invs.length === 0) return [];
  const h = invs[0];
  const rest = fenceInvocationSubtree(invs.slice(1), rootId);
  if (h.ancestors.has(rootId) || h.invokeId === rootId) {
    return [
      {
        ...h,
        active: h.invokeId === rootId ? false : h.active,
        fenced: true,
      },
      ...rest,
    ];
  }
  return [h, ...rest];
}

/** Fence every invocation belonging to `stepId` (called synchronously on `abortStep` / `finishStep`). */
export function fenceStepInvocations(
  invs: InvocationRecord[],
  stepId: number,
): InvocationRecord[] {
  //@ verify
  //@ ensures \result.length === invs.length
  //@ ensures forall(i, 0 <= i && i < invs.length ==> \result[i].invokeId === invs[i].invokeId && \result[i].parentId === invs[i].parentId && \result[i].stepId === invs[i].stepId && \result[i].genId === invs[i].genId && \result[i].mode === invs[i].mode && \result[i].ancestors === invs[i].ancestors && \result[i].active === invs[i].active)
  //@ ensures forall(i, 0 <= i && i < invs.length ==> \result[i].fenced === (invs[i].fenced || invs[i].stepId === stepId))
  if (invs.length === 0) return [];
  const h = invs[0];
  const rest = fenceStepInvocations(invs.slice(1), stepId);
  if (h.stepId === stepId) {
    return [{ ...h, fenced: true }, ...rest];
  }
  return [h, ...rest];
}

/** Fence every invocation running on `genId` (called after shadow verifiers and before promotion to live). */
export function fenceGenerationInvocations(
  invs: InvocationRecord[],
  genId: number,
): InvocationRecord[] {
  //@ verify
  //@ ensures \result.length === invs.length
  //@ ensures forall(i, 0 <= i && i < invs.length ==> \result[i].invokeId === invs[i].invokeId && \result[i].parentId === invs[i].parentId && \result[i].stepId === invs[i].stepId && \result[i].genId === invs[i].genId && \result[i].mode === invs[i].mode && \result[i].ancestors === invs[i].ancestors && \result[i].active === invs[i].active)
  //@ ensures forall(i, 0 <= i && i < invs.length ==> \result[i].fenced === (invs[i].fenced || invs[i].genId === genId))
  if (invs.length === 0) return [];
  const h = invs[0];
  const rest = fenceGenerationInvocations(invs.slice(1), genId);
  if (h.genId === genId) {
    return [{ ...h, fenced: true }, ...rest];
  }
  return [h, ...rest];
}

/** Count currently authorized live invocations matching `invokeId` (active, unfenced, live, running step). */
export function countAuthorizedLiveInvocation(
  invs: InvocationRecord[],
  steps: InFlightStep[],
  invokeId: number,
): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= invs.length
  //@ ensures (\result === 0) <==> forall(i, 0 <= i && i < invs.length ==> (invs[i].invokeId !== invokeId || !invs[i].active || invs[i].fenced || invs[i].mode !== "live" || (invs[i].stepId >= 0 && countRunningStep(steps, invs[i].stepId) === 0)))
  if (invs.length === 0) return 0;
  const h = invs[0];
  const ok =
    h.invokeId === invokeId &&
    h.active &&
    !h.fenced &&
    h.mode === "live" &&
    (h.stepId < 0 || countRunningStep(steps, h.stepId) > 0);
  return (ok ? 1 : 0) + countAuthorizedLiveInvocation(invs.slice(1), steps, invokeId);
}

/**
 * Unifying Effect-Authorization Guard for live host mutations (`cell.set`, `note.write`):
 * Every live host effect must belong to an active, unfenced, `"live"` invocation on a committed,
 * live, sound generation whose owning step (if any) is still `"running"`.
 */
export function canApplyLiveEffect(
  inv: InvocationRecord,
  gen: GenRecord,
  steps: InFlightStep[],
): boolean {
  //@ verify
  //@ ensures \result === (inv.active && !inv.fenced && inv.mode === "live" && inv.genId === gen.genId && gen.committed && !gen.reclaiming && !gen.terminated && gen.wellFormed && gen.capsSafe && (inv.stepId < 0 || countRunningStep(steps, inv.stepId) > 0))
  return (
    inv.active &&
    !inv.fenced &&
    inv.mode === "live" &&
    inv.genId === gen.genId &&
    gen.committed &&
    !gen.reclaiming &&
    !gen.terminated &&
    gen.wellFormed &&
    gen.capsSafe &&
    (inv.stepId < 0 || countRunningStep(steps, inv.stepId) > 0)
  );
}

// --- Capability Admission, Swap Lifecycle, Rollback & RCU Reclamation ---

/**
 * Monotone capability non-escalation check for non-root self-modification proposals:
 * - proposer must hold `proposeCap`;
 * - candidate may never hold the protected control-plane `rootCap`;
 * - every capability requested for the candidate must already be held by the proposer.
 */
export function canProposeCaps(
  proposerCaps: Set<string>,
  requestedCaps: Set<string>,
  proposeCap: string,
  rootCap: string,
): boolean {
  //@ verify
  //@ ensures \result === (proposerCaps.has(proposeCap) && !requestedCaps.has(rootCap) && forall(c, requestedCaps.has(c) ==> proposerCaps.has(c)))
  if (!proposerCaps.has(proposeCap)) return false;
  if (requestedCaps.has(rootCap)) return false;
  for (const c of requestedCaps) {
    if (!proposerCaps.has(c)) return false;
  }
  return true;
}

/** Authorization predicate for invoking a capability-gated operation or protocol. */
export function canAuthorize(callerCaps: Set<string>, requiredCap: string): boolean {
  //@ verify
  //@ ensures \result === (requiredCap === "" || callerCaps.has(requiredCap))
  return requiredCap === "" || callerCaps.has(requiredCap);
}

/**
 * Admission guard for staging a new candidate generation.
 * Enforces:
 *  - idle swap phase,
 *  - base generation freshness (`baseGenId === activeGenId`, blocking stale proposals after rollback),
 *  - origin computation authorization (`originInvokeId < 0` for host, or still-authorized live invocation),
 *  - proposer capability, static well-formedness, and capability safety.
 */
export function canStageGeneration(
  swap: SwapPhase,
  baseGenId: number,
  activeGenId: number,
  originInvokeId: number,
  invs: InvocationRecord[],
  steps: InFlightStep[],
  proposerAllowed: boolean,
  wellFormed: boolean,
  capsSafe: boolean,
): boolean {
  //@ verify
  //@ ensures \result === (swap.tag === "idle" && baseGenId === activeGenId && (originInvokeId < 0 || countAuthorizedLiveInvocation(invs, steps, originInvokeId) > 0) && proposerAllowed && wellFormed && capsSafe)
  return (
    swap.tag === "idle" &&
    baseGenId === activeGenId &&
    (originInvokeId < 0 || countAuthorizedLiveInvocation(invs, steps, originInvokeId) > 0) &&
    proposerAllowed &&
    wellFormed &&
    capsSafe
  );
}

/** Guard for starting shadow replay / verification on the staged candidate. */
export function canBeginShadow(swap: SwapPhase, candidateId: number): boolean {
  //@ verify
  //@ ensures \result === (swap.tag === "staged" && swap.candidateId === candidateId)
  return swap.tag === "staged" && swap.candidateId === candidateId;
}

/**
 * Admission guard for atomically flipping the active generation to `candidate`.
 * Crucially re-verifies origin computation authorization at commit time (`swap.originInvokeId < 0`
 * or `countAuthorizedLiveInvocation(invs, steps, swap.originInvokeId) > 0`), closing the
 * aborted-turn / raced-`evolve.propose` commit gap as a kernel invariant.
 */
export function canCommitGeneration(
  swap: SwapPhase,
  candidate: GenRecord,
  invs: InvocationRecord[],
  steps: InFlightStep[],
): boolean {
  //@ verify
  //@ ensures \result === (swap.tag === "shadow" && swap.candidateId === candidate.genId && (swap.originInvokeId < 0 || countAuthorizedLiveInvocation(invs, steps, swap.originInvokeId) > 0) && candidate.wellFormed && candidate.capsSafe && candidate.shadowPassed && !candidate.committed && !candidate.reclaiming && !candidate.terminated)
  return (
    swap.tag === "shadow" &&
    swap.candidateId === candidate.genId &&
    (swap.originInvokeId < 0 || countAuthorizedLiveInvocation(invs, steps, swap.originInvokeId) > 0) &&
    candidate.wellFormed &&
    candidate.capsSafe &&
    candidate.shadowPassed &&
    !candidate.committed &&
    !candidate.reclaiming &&
    !candidate.terminated
  );
}

/** Guard for aborting an in-progress staged or shadow swap. */
export function canAbortSwap(swap: SwapPhase): boolean {
  //@ verify
  //@ ensures \result === (swap.tag !== "idle")
  return swap.tag !== "idle";
}

/**
 * Guard for rolling back from `activeGen` to the live rollback anchor `targetGen`.
 * Only allowed when no swap is in flight and `targetGen` is the designated live (non-reclaiming) anchor.
 */
export function canRollback(
  swap: SwapPhase,
  activeGen: GenRecord,
  targetGen: GenRecord,
  rollbackGenId: number,
): boolean {
  //@ verify
  //@ ensures \result === (swap.tag === "idle" && activeGen.genId !== targetGen.genId && targetGen.genId === rollbackGenId && rollbackGenId >= 0 && targetGen.committed && !targetGen.reclaiming && !targetGen.terminated && targetGen.wellFormed && targetGen.capsSafe)
  return (
    swap.tag === "idle" &&
    activeGen.genId !== targetGen.genId &&
    targetGen.genId === rollbackGenId &&
    rollbackGenId >= 0 &&
    targetGen.committed &&
    !targetGen.reclaiming &&
    !targetGen.terminated &&
    targetGen.wellFormed &&
    targetGen.capsSafe
  );
}

/**
 * Guard deciding whether a parent generation is still live and eligible to serve
 * as the next rollback anchor after a rollback.
 * Crucially excludes generations with `reclaiming === true` so a rollback overlapping
 * with async Worker shutdown falls back to Gen 0 instead of acquiring a dying anchor.
 */
export function canUseAsRollbackAnchor(g: GenRecord): boolean {
  //@ verify
  //@ ensures \result === (g.committed && !g.reclaiming && !g.terminated && g.wellFormed && g.capsSafe)
  return g.committed && !g.reclaiming && !g.terminated && g.wellFormed && g.capsSafe;
}

/**
 * Compute the next rollback anchor after rolling back onto `newActive`:
 * - Gen 0 (the bootstrap keel) has no rollback target (-1).
 * - Otherwise, prefer `newActive.parentId` if still usable (`canUseAsRollbackAnchor`);
 *   fall back to Gen 0 (the permanent unbrickable bootstrap keel) if intermediate
 *   ancestors are already reclaiming or terminated.
 */
export function nextRollbackAnchor(newActive: GenRecord, parentUsable: boolean): number {
  //@ verify
  //@ ensures \result === (newActive.genId === 0 ? -1 : (newActive.parentId >= 0 && parentUsable ? newActive.parentId : 0))
  if (newActive.genId === 0) return -1;
  if (newActive.parentId >= 0 && parentUsable) return newActive.parentId;
  return 0;
}

/**
 * Guard for pinning a new agent effect step onto `activeGen`:
 * - `activeGen` must be committed, live (not reclaiming/terminated), well-formed, and capability-safe;
 * - `sessionId` must have zero in-flight steps across all generations (prevents overlapping
 *   same-session turns across generations from clobbering durable session cells).
 */
export function canStartStep(
  activeGen: GenRecord,
  steps: InFlightStep[],
  sessionId: number,
): boolean {
  //@ verify
  //@ ensures \result === (activeGen.committed && !activeGen.reclaiming && !activeGen.terminated && activeGen.wellFormed && activeGen.capsSafe && countSessionSteps(steps, sessionId) === 0)
  return (
    activeGen.committed &&
    !activeGen.reclaiming &&
    !activeGen.terminated &&
    activeGen.wellFormed &&
    activeGen.capsSafe &&
    countSessionSteps(steps, sessionId) === 0
  );
}

/**
 * Phase 1 of split-phase RCU reclamation (synchronous control-plane reservation):
 * A generation may transition to `reclaiming` (initiating async Worker shutdown) iff it is:
 *  1. not already reclaiming and not already terminated,
 *  2. not the permanent bootstrap keel (gen 0),
 *  3. not the active generation,
 *  4. not the current rollback anchor (`rollbackGenId`),
 *  5. not the currently staged/shadow candidate, and
 *  6. referenced by zero pinned in-flight steps.
 */
export function canBeginTerminateGeneration(
  g: GenRecord,
  activeGenId: number,
  rollbackGenId: number,
  swap: SwapPhase,
  steps: InFlightStep[],
): boolean {
  //@ verify
  //@ ensures \result === (!g.reclaiming && !g.terminated && g.genId !== 0 && g.genId !== activeGenId && g.genId !== rollbackGenId && (swap.tag === "idle" || swap.candidateId !== g.genId) && countPinnedSteps(steps, g.genId) === 0)
  return (
    !g.reclaiming &&
    !g.terminated &&
    g.genId !== 0 &&
    g.genId !== activeGenId &&
    g.genId !== rollbackGenId &&
    (swap.tag === "idle" || swap.candidateId !== g.genId) &&
    countPinnedSteps(steps, g.genId) === 0
  );
}

/**
 * Phase 2 of split-phase RCU reclamation (async Worker shutdown completion):
 * A generation may finish termination iff reclamation was previously initiated and not yet completed.
 */
export function canCompleteTerminateGeneration(g: GenRecord): boolean {
  //@ verify
  //@ ensures \result === (g.reclaiming && !g.terminated)
  return g.reclaiming && !g.terminated;
}
