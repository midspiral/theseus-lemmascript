//@ backend dafny

/**
 * Theseus Essence Kernel — the complete formally verified core (~270 lines).
 *
 * Five laws of reasonable reflection, all verified unbounded in Dafny via LemmaScript
 * and checked at the transition-system level in Quint (`specs/kernel.qnt`):
 *   1. Referential well-formedness & deterministic open-protocol resolution / retraction
 *   2. Monotone capability non-escalation (`capsSafe`)
 *   3. Two-gate admission (`preBootPassed` BEFORE shadow boot, `shadowPassed` BEFORE commit)
 *   4. RCU step pinning, split-phase reclamation & unbrickable rollback to Gen 0
 *   5. Effect authorization (`canApplyLiveEffect` + sticky shadow taint)
 */

export type Policy = "unique" | "ordered";

export interface ModuleSpec {
  id: string;
  caps: Set<string>;
}

export interface ProtocolDef {
  id: string;
  owner: string;
  policy: Policy;
}

export interface Contribution {
  id: string;
  protocolId: string;
  owner: string;
  priority: number;
  moduleId: string;
  exportName: string;
}

export type SwapPhase =
  | { tag: "idle" }
  | { tag: "staged"; candidateId: number; originInvokeId: number }
  | { tag: "shadow"; candidateId: number; originInvokeId: number };

export interface GenRecord {
  genId: number;
  /** Parent generation ID, or -1 for the permanent bootstrap keel (gen 0). */
  parentId: number;
  valid: boolean;
  capsSafe: boolean;
  /** True only after host `preBootGate` approves the generation BEFORE spawning its Worker. */
  preBootPassed: boolean;
  /** True only after isolated shadow Worker execution passes host `shadowGate`. */
  shadowPassed: boolean;
  committed: boolean;
  /** Set synchronously before async `worker.terminate()` (split-phase RCU reclamation). */
  reclaiming: boolean;
  terminated: boolean;
}

export interface Step {
  stepId: number;
  sessionId: number;
  genId: number;
  aborting: boolean;
}

export interface Invocation {
  invokeId: number;
  /** Owning step ID, or -1 for host-initiated probes. */
  stepId: number;
  genId: number;
  /** Frozen at invocation creation; children of shadow invocations are always shadow. */
  shadow: boolean;
  active: boolean;
  fenced: boolean;
}

// =========================================================================
// 1. Open Protocols, Well-Formedness, Retraction & Priority Resolution
// =========================================================================

export function hasModule(mods: ModuleSpec[], id: string): boolean {
  //@ verify
  //@ ensures \result <==> exists(i, 0 <= i && i < mods.length && mods[i].id === id)
  if (mods.length === 0) return false;
  const h = mods[0];
  if (h.id === id) return true;
  return hasModule(mods.slice(1), id);
}

export function hasProtocol(protos: ProtocolDef[], id: string): boolean {
  //@ verify
  //@ ensures \result <==> exists(i, 0 <= i && i < protos.length && protos[i].id === id)
  if (protos.length === 0) return false;
  const h = protos[0];
  if (h.id === id) return true;
  return hasProtocol(protos.slice(1), id);
}

export function countContribs(contribs: Contribution[], protocolId: string): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= contribs.length
  if (contribs.length === 0) return 0;
  return (contribs[0].protocolId === protocolId ? 1 : 0) + countContribs(contribs.slice(1), protocolId);
}

export function hasContribKey(contribs: Contribution[], protocolId: string, id: string): boolean {
  //@ verify
  //@ ensures \result <==> exists(i, 0 <= i && i < contribs.length && contribs[i].protocolId === protocolId && contribs[i].id === id)
  if (contribs.length === 0) return false;
  const h = contribs[0];
  if (h.protocolId === protocolId && h.id === id) return true;
  return hasContribKey(contribs.slice(1), protocolId, id);
}

export function uniqueModuleIds(mods: ModuleSpec[]): boolean {
  //@ verify
  if (mods.length <= 1) return true;
  if (hasModule(mods.slice(1), mods[0].id)) return false;
  return uniqueModuleIds(mods.slice(1));
}

export function uniqueProtocolIds(protos: ProtocolDef[]): boolean {
  //@ verify
  if (protos.length <= 1) return true;
  if (hasProtocol(protos.slice(1), protos[0].id)) return false;
  return uniqueProtocolIds(protos.slice(1));
}

export function uniqueContribKeys(contribs: Contribution[]): boolean {
  //@ verify
  if (contribs.length <= 1) return true;
  if (hasContribKey(contribs.slice(1), contribs[0].protocolId, contribs[0].id)) return false;
  return uniqueContribKeys(contribs.slice(1));
}

export function protosValid(
  mods: ModuleSpec[],
  protos: ProtocolDef[],
  contribs: Contribution[],
): boolean {
  //@ verify
  if (protos.length === 0) return true;
  const p = protos[0];
  if (!hasModule(mods, p.owner)) return false;
  if (p.policy === "unique" && countContribs(contribs, p.id) > 1) return false;
  return protosValid(mods, protos.slice(1), contribs);
}

export function contribsValid(
  mods: ModuleSpec[],
  protos: ProtocolDef[],
  contribs: Contribution[],
): boolean {
  //@ verify
  if (contribs.length === 0) return true;
  const c = contribs[0];
  if (!hasModule(mods, c.owner) || !hasModule(mods, c.moduleId) || !hasProtocol(protos, c.protocolId)) {
    return false;
  }
  return contribsValid(mods, protos, contribs.slice(1));
}

/** Referential soundness & policy cardinality invariant for any generation blueprint. */
export function generationValid(
  mods: ModuleSpec[],
  protos: ProtocolDef[],
  contribs: Contribution[],
): boolean {
  //@ verify
  return (
    uniqueModuleIds(mods) &&
    uniqueProtocolIds(protos) &&
    uniqueContribKeys(contribs) &&
    protosValid(mods, protos, contribs) &&
    contribsValid(mods, protos, contribs)
  );
}

export function retractOwnerProtocols(protos: ProtocolDef[], owner: string): ProtocolDef[] {
  //@ verify
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i].owner !== owner)
  //@ ensures forall(i, 0 <= i && i < \result.length ==> protos.includes(\result[i]))
  if (protos.length === 0) return [];
  const rest = retractOwnerProtocols(protos.slice(1), owner);
  return protos[0].owner === owner ? rest : [protos[0], ...rest];
}

export function retractOwnerContribs(
  contribs: Contribution[],
  survivingProtos: ProtocolDef[],
  owner: string,
): Contribution[] {
  //@ verify
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i].owner !== owner && \result[i].moduleId !== owner && hasProtocol(survivingProtos, \result[i].protocolId))
  //@ ensures forall(i, 0 <= i && i < \result.length ==> contribs.includes(\result[i]))
  if (contribs.length === 0) return [];
  const c = contribs[0];
  const rest = retractOwnerContribs(contribs.slice(1), survivingProtos, owner);
  if (c.owner === owner || c.moduleId === owner || !hasProtocol(survivingProtos, c.protocolId)) {
    return rest;
  }
  return [c, ...rest];
}

export function insertByPriorityDesc(sorted: Contribution[], item: Contribution): Contribution[] {
  //@ verify
  //@ ensures \result.length === sorted.length + 1
  if (sorted.length === 0) return [item];
  if (item.priority >= sorted[0].priority) return [item, ...sorted];
  return [sorted[0], ...insertByPriorityDesc(sorted.slice(1), item)];
}

export function resolveProtocol(contribs: Contribution[], protocolId: string): Contribution[] {
  //@ verify
  if (contribs.length === 0) return [];
  const rest = resolveProtocol(contribs.slice(1), protocolId);
  return contribs[0].protocolId === protocolId ? insertByPriorityDesc(rest, contribs[0]) : rest;
}

// =========================================================================
// 2. Monotone Capability Non-Escalation
// =========================================================================

export function moduleCapsSafe(
  proposerCaps: Set<string>,
  requestedCaps: Set<string>,
  evolveCap: string,
  rootCap: string,
): boolean {
  //@ verify
  //@ ensures \result === (proposerCaps.has(evolveCap) && !requestedCaps.has(rootCap) && forall(c, requestedCaps.has(c) ==> proposerCaps.has(c)))
  if (!proposerCaps.has(evolveCap)) return false;
  if (requestedCaps.has(rootCap)) return false;
  for (const c of requestedCaps) {
    if (!proposerCaps.has(c)) return false;
  }
  return true;
}

export function capsSafe(
  proposerCaps: Set<string>,
  mods: ModuleSpec[],
  evolveCap: string,
  rootCap: string,
): boolean {
  //@ verify
  //@ ensures \result <==> (proposerCaps.has(evolveCap) && forall(i, 0 <= i && i < mods.length ==> !mods[i].caps.has(rootCap) && forall(c, mods[i].caps.has(c) ==> proposerCaps.has(c))))
  if (!proposerCaps.has(evolveCap)) return false;
  for (let i = 0; i < mods.length; i++) {
    if (!moduleCapsSafe(proposerCaps, mods[i].caps, evolveCap, rootCap)) return false;
  }
  return true;
}

// =========================================================================
// 3. Step Pinning, Invocation Authorization & Two-Gate Swap Lifecycle
// =========================================================================

export function countPinnedSteps(steps: Step[], genId: number): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= steps.length
  //@ ensures (\result === 0) <==> forall(i, 0 <= i && i < steps.length ==> steps[i].genId !== genId)
  if (steps.length === 0) return 0;
  return (steps[0].genId === genId ? 1 : 0) + countPinnedSteps(steps.slice(1), genId);
}

export function countSessionSteps(steps: Step[], sessionId: number): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= steps.length
  //@ ensures (\result === 0) <==> forall(i, 0 <= i && i < steps.length ==> steps[i].sessionId !== sessionId)
  if (steps.length === 0) return 0;
  return (steps[0].sessionId === sessionId ? 1 : 0) + countSessionSteps(steps.slice(1), sessionId);
}

export function hasRunningStep(steps: Step[], stepId: number): boolean {
  //@ verify
  //@ ensures \result <==> exists(i, 0 <= i && i < steps.length && steps[i].stepId === stepId && !steps[i].aborting)
  if (steps.length === 0) return false;
  const h = steps[0];
  if (h.stepId === stepId && !h.aborting) return true;
  return hasRunningStep(steps.slice(1), stepId);
}

/** Sticky shadow taint: children of shadow invocations or uncommitted gens are always shadow. */
export function childIsShadow(parentShadow: boolean, genCommitted: boolean): boolean {
  //@ verify
  //@ ensures \result === (parentShadow || !genCommitted)
  return parentShadow || !genCommitted;
}

export function isAuthorizedLive(invs: Invocation[], steps: Step[], invokeId: number): boolean {
  //@ verify
  //@ ensures \result <==> exists(i, 0 <= i && i < invs.length && invs[i].invokeId === invokeId && invs[i].active && !invs[i].fenced && !invs[i].shadow && (invs[i].stepId < 0 || hasRunningStep(steps, invs[i].stepId)))
  if (invs.length === 0) return false;
  const h = invs[0];
  if (h.invokeId === invokeId && h.active && !h.fenced && !h.shadow && (h.stepId < 0 || hasRunningStep(steps, h.stepId))) {
    return true;
  }
  return isAuthorizedLive(invs.slice(1), steps, invokeId);
}

/** Unifying effect guard: live state mutations require an active, unfenced, non-shadow invocation on a sound live gen. */
export function canApplyLiveEffect(inv: Invocation, gen: GenRecord, steps: Step[]): boolean {
  //@ verify
  //@ ensures \result === (inv.active && !inv.fenced && !inv.shadow && inv.genId === gen.genId && gen.committed && !gen.reclaiming && !gen.terminated && gen.valid && gen.capsSafe && gen.preBootPassed && (inv.stepId < 0 || hasRunningStep(steps, inv.stepId)))
  return (
    inv.active &&
    !inv.fenced &&
    !inv.shadow &&
    inv.genId === gen.genId &&
    gen.committed &&
    !gen.reclaiming &&
    !gen.terminated &&
    gen.valid &&
    gen.capsSafe &&
    gen.preBootPassed &&
    (inv.stepId < 0 || hasRunningStep(steps, inv.stepId))
  );
}

/** Stage a candidate generation (idle swap, fresh base gen, authorized origin, valid & monotone caps). */
export function canStage(
  swap: SwapPhase,
  baseGenId: number,
  activeGenId: number,
  originInvokeId: number,
  invs: Invocation[],
  steps: Step[],
  valid: boolean,
  capsOk: boolean,
): boolean {
  //@ verify
  //@ ensures \result === (swap.tag === "idle" && baseGenId === activeGenId && (originInvokeId < 0 || isAuthorizedLive(invs, steps, originInvokeId)) && valid && capsOk)
  return (
    swap.tag === "idle" &&
    baseGenId === activeGenId &&
    (originInvokeId < 0 || isAuthorizedLive(invs, steps, originInvokeId)) &&
    valid &&
    capsOk
  );
}

/** Enter shadow execution ONLY after host `preBootGate` has approved the staged blueprint. */
export function canBeginShadow(swap: SwapPhase, candidate: GenRecord): boolean {
  //@ verify
  //@ ensures \result === (swap.tag === "staged" && swap.candidateId === candidate.genId && candidate.valid && candidate.capsSafe && candidate.preBootPassed && !candidate.committed && !candidate.reclaiming && !candidate.terminated)
  return (
    swap.tag === "staged" &&
    swap.candidateId === candidate.genId &&
    candidate.valid &&
    candidate.capsSafe &&
    candidate.preBootPassed &&
    !candidate.committed &&
    !candidate.reclaiming &&
    !candidate.terminated
  );
}

/** Atomically commit ONLY after both gates pass AND originating invocation is still live/authorized. */
export function canCommit(
  swap: SwapPhase,
  candidate: GenRecord,
  invs: Invocation[],
  steps: Step[],
): boolean {
  //@ verify
  //@ ensures \result === (swap.tag === "shadow" && swap.candidateId === candidate.genId && (swap.originInvokeId < 0 || isAuthorizedLive(invs, steps, swap.originInvokeId)) && candidate.valid && candidate.capsSafe && candidate.preBootPassed && candidate.shadowPassed && !candidate.committed && !candidate.reclaiming && !candidate.terminated)
  return (
    swap.tag === "shadow" &&
    swap.candidateId === candidate.genId &&
    (swap.originInvokeId < 0 || isAuthorizedLive(invs, steps, swap.originInvokeId)) &&
    candidate.valid &&
    candidate.capsSafe &&
    candidate.preBootPassed &&
    candidate.shadowPassed &&
    !candidate.committed &&
    !candidate.reclaiming &&
    !candidate.terminated
  );
}

export function canAbortSwap(swap: SwapPhase): boolean {
  //@ verify
  //@ ensures \result === (swap.tag !== "idle")
  return swap.tag !== "idle";
}

// =========================================================================
// 4. RCU Pinning, Unbrickable Rollback & Split-Phase Reclamation
// =========================================================================

export function canStartStep(activeGen: GenRecord, steps: Step[], sessionId: number): boolean {
  //@ verify
  //@ ensures \result === (activeGen.committed && !activeGen.reclaiming && !activeGen.terminated && activeGen.valid && activeGen.capsSafe && activeGen.preBootPassed && countSessionSteps(steps, sessionId) === 0)
  return (
    activeGen.committed &&
    !activeGen.reclaiming &&
    !activeGen.terminated &&
    activeGen.valid &&
    activeGen.capsSafe &&
    activeGen.preBootPassed &&
    countSessionSteps(steps, sessionId) === 0
  );
}

export function canUseRollbackAnchor(g: GenRecord): boolean {
  //@ verify
  //@ ensures \result === (g.committed && !g.reclaiming && !g.terminated && g.valid && g.capsSafe && g.preBootPassed)
  return g.committed && !g.reclaiming && !g.terminated && g.valid && g.capsSafe && g.preBootPassed;
}

export function canRollback(
  swap: SwapPhase,
  activeGen: GenRecord,
  targetGen: GenRecord,
  rollbackGenId: number,
): boolean {
  //@ verify
  //@ ensures \result === (swap.tag === "idle" && activeGen.genId !== targetGen.genId && targetGen.genId === rollbackGenId && rollbackGenId >= 0 && canUseRollbackAnchor(targetGen))
  return (
    swap.tag === "idle" &&
    activeGen.genId !== targetGen.genId &&
    targetGen.genId === rollbackGenId &&
    rollbackGenId >= 0 &&
    canUseRollbackAnchor(targetGen)
  );
}

/** Next rollback anchor after rolling back onto `newActive` (always falls back to Gen 0). */
export function nextRollbackAnchor(newActive: GenRecord, parentUsable: boolean): number {
  //@ verify
  //@ ensures \result === (newActive.genId === 0 ? -1 : (newActive.parentId >= 0 && parentUsable ? newActive.parentId : 0))
  if (newActive.genId === 0) return -1;
  if (newActive.parentId >= 0 && parentUsable) return newActive.parentId;
  return 0;
}

/** Split-phase RCU reclamation phase 1: never reclaim Gen 0, active, rollback anchor, swap candidate, or pinned gen. */
export function canBeginReclaim(
  g: GenRecord,
  activeGenId: number,
  rollbackGenId: number,
  swap: SwapPhase,
  steps: Step[],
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

export function canFinishReclaim(g: GenRecord): boolean {
  //@ verify
  //@ ensures \result === (g.reclaiming && !g.terminated)
  return g.reclaiming && !g.terminated;
}
