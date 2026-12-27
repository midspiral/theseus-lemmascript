// Theseus — Contract-Linked Transition-System Model (Quint / TLC)
//
// Imports the EXACT LemmaScript-verified guards lowered from `src/kernel.ts` into
// `src/kernel.contracts.qnt` by `lemmascript-quint`.
//
// Verified global safety invariants (`Safety`):
//   1. TwoGateAdmissionInv        — no shadow without preBootPassed; no commit without both gates
//   2. OriginAuthorizedCommitInv  — aborted/fenced computations can NEVER commit a generation
//   3. ActiveLiveInv              — active generation is always committed, live, and sound
//   4. UnbrickableRollbackInv     — Gen 0 is never reclaimed; non-0 active gen always has a live anchor
//   5. RcuPinningInv              — no in-flight step ever points to a reclaiming or terminated gen
//   6. SessionExclusionInv        — at most one in-flight step per session across all generations
//   7. NoUnauthorizedEffectInv    — shadow/fenced/inactive invocations can NEVER apply live effects

module kernel_base {
  import kernel_contracts.* from "../src/kernel.contracts"

  pure val MAX_GEN = 3
  pure val MAX_STEPS = 3
  pure val MAX_INVS = 6
  pure val SESSIONS = Set(1, 2)

  var gens: int -> GenRecord
  var activeGenId: int
  var rollbackGenId: int
  var swap: SwapPhase
  var nextGenId: int
  var steps: List[Step]
  var nextStepId: int
  var invs: List[Invocation]
  var nextInvId: int
  var unauthorizedCommits: int
  var unauthorizedEffects: int

  pure def listRemoveStep(xs: List[Step], sid: int): List[Step] =
    xs.foldl(List(), (acc, s) => if (s.stepId == sid) acc else acc.append(s))

  pure def listMarkStepAborting(xs: List[Step], sid: int): List[Step] =
    xs.foldl(List(), (acc, s) => acc.append(if (s.stepId == sid) { ...s, aborting: true } else s))

  pure def listFenceStep(xs: List[Invocation], sid: int): List[Invocation] =
    xs.foldl(List(), (acc, i) => acc.append(if (i.stepId == sid) { ...i, fenced: true } else i))

  pure def listRemoveStepInvs(xs: List[Invocation], sid: int): List[Invocation] =
    xs.foldl(List(), (acc, i) => if (i.stepId == sid) acc else acc.append(i))

  pure def listRemoveGenInvs(xs: List[Invocation], gid: int): List[Invocation] =
    xs.foldl(List(), (acc, i) => if (i.genId == gid) acc else acc.append(i))

  action unchangedAll = all {
    gens' = gens,
    activeGenId' = activeGenId,
    rollbackGenId' = rollbackGenId,
    swap' = swap,
    nextGenId' = nextGenId,
    steps' = steps,
    nextStepId' = nextStepId,
    invs' = invs,
    nextInvId' = nextInvId,
    unauthorizedCommits' = unauthorizedCommits,
    unauthorizedEffects' = unauthorizedEffects,
  }

  action init = all {
    gens' = Map(0 -> {
      genId: 0, parentId: -1,
      valid: true, capsSafe: true, preBootPassed: true, shadowPassed: true,
      committed: true, reclaiming: false, terminated: false
    }),
    activeGenId' = 0,
    rollbackGenId' = -1,
    swap' = Idle,
    nextGenId' = 1,
    steps' = List(),
    nextStepId' = 1,
    invs' = List(),
    nextInvId' = 1,
    unauthorizedCommits' = 0,
    unauthorizedEffects' = 0,
  }

  // Stage a candidate generation via the verified `canStage` contract (only from host or an invocation on activeGenId).
  action stageGeneration = {
    val originIds = invs.foldl(Set(-1), (acc, i) => if (i.genId == activeGenId) acc.union(Set(i.invokeId)) else acc)
    nondet originId = originIds.oneOf()
    nondet baseId = gens.keys().oneOf()
    nondet valid = Set(true, false).oneOf()
    nondet capsOk = Set(true, false).oneOf()
    all {
      nextGenId <= MAX_GEN,
      canStage(swap, baseId, activeGenId, originId, invs, steps, valid, capsOk),
      gens' = gens.put(nextGenId, {
        genId: nextGenId, parentId: activeGenId,
        valid: valid, capsSafe: capsOk, preBootPassed: false, shadowPassed: false,
        committed: false, reclaiming: false, terminated: false
      }),
      swap' = Staged({ candidateId: nextGenId, originInvokeId: originId }),
      nextGenId' = nextGenId + 1,
      activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      steps' = steps, nextStepId' = nextStepId,
      invs' = invs, nextInvId' = nextInvId,
      unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  // Gate 1: Host `preBootGate` approves staged blueprint BEFORE spawning a Worker.
  action passPreBoot = match swap {
    | Staged(r) => all {
        gens.keys().contains(r.candidateId),
        not(gens.get(r.candidateId).preBootPassed),
        gens' = gens.put(r.candidateId, { ...gens.get(r.candidateId), preBootPassed: true }),
        swap' = swap, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
        nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
        invs' = invs, nextInvId' = nextInvId,
        unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
      }
    | _ => all { false, unchangedAll }
  }

  // Enter shadow Worker execution ONLY when verified `canBeginShadow` (requiring preBootPassed) holds
  // and the originating invocation (if any) is still live/authorized.
  action beginShadow = match swap {
    | Staged(r) => {
        val c = gens.get(r.candidateId)
        all {
          nextInvId <= MAX_INVS,
          r.originInvokeId < 0 or isAuthorizedLive(invs, steps, r.originInvokeId),
          canBeginShadow(swap, c),
          swap' = Shadow(r),
          invs' = invs.append({
            invokeId: nextInvId, stepId: -1, genId: r.candidateId,
            shadow: childIsShadow(true, c.committed), active: true, fenced: false
          }),
          nextInvId' = nextInvId + 1,
          gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
          nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
          unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
        }
      }
    | _ => all { false, unchangedAll }
  }

  // Gate 2: Isolated shadow Worker passes empirical `shadowGate`, fencing all shadow invocations.
  action passShadow = match swap {
    | Shadow(r) => all {
        not(gens.get(r.candidateId).shadowPassed),
        gens' = gens.put(r.candidateId, { ...gens.get(r.candidateId), shadowPassed: true }),
        invs' = listRemoveGenInvs(invs, r.candidateId),
        swap' = swap, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
        nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
        nextInvId' = nextInvId,
        unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
      }
    | _ => all { false, unchangedAll }
  }

  // Atomic commit gated by verified `canCommit` (including commit-time origin authorization!).
  action commitGeneration = match swap {
    | Shadow(r) => {
        val c = gens.get(r.candidateId)
        val originOk = r.originInvokeId < 0 or isAuthorizedLive(invs, steps, r.originInvokeId)
        all {
          canCommit(swap, c, invs, steps),
          gens' = gens.put(r.candidateId, { ...c, committed: true }),
          activeGenId' = r.candidateId,
          rollbackGenId' = activeGenId,
          swap' = Idle,
          unauthorizedCommits' = if (originOk) unauthorizedCommits else unauthorizedCommits + 1,
          nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
          invs' = invs, nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
        }
      }
    | _ => all { false, unchangedAll }
  }

  action abortSwap = all {
    canAbortSwap(swap),
    swap' = Idle,
    invs' = listRemoveGenInvs(invs, SwapPhase_candidateId(swap)),
    gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
    nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
    nextInvId' = nextInvId,
    unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
  }

  action startStep = {
    nondet sess = SESSIONS.oneOf()
    val g = gens.get(activeGenId)
    all {
      nextStepId <= MAX_STEPS,
      nextInvId <= MAX_INVS,
      canStartStep(g, steps, sess),
      steps' = steps.append({ stepId: nextStepId, sessionId: sess, genId: activeGenId, aborting: false }),
      invs' = invs.append({
        invokeId: nextInvId, stepId: nextStepId, genId: activeGenId,
        shadow: false, active: true, fenced: false
      }),
      nextStepId' = nextStepId + 1,
      nextInvId' = nextInvId + 1,
      gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId,
      unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  action abortStep = {
    val running = steps.foldl(Set(), (acc, s) => if (not(s.aborting)) acc.union(Set(s.stepId)) else acc)
    all {
      running.size() > 0,
      nondet sid = running.oneOf()
      all {
        steps' = listMarkStepAborting(steps, sid),
        invs' = listFenceStep(invs, sid),
        gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
        swap' = swap, nextGenId' = nextGenId, nextStepId' = nextStepId,
        nextInvId' = nextInvId,
        unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
      }
    }
  }

  action finishStep = {
    val activeStepIds = steps.foldl(Set(), (acc, s) => acc.union(Set(s.stepId)))
    all {
      activeStepIds.size() > 0,
      nondet sid = activeStepIds.oneOf()
      all {
        steps' = listRemoveStep(steps, sid),
        invs' = listRemoveStepInvs(invs, sid),
        gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
        swap' = swap, nextGenId' = nextGenId, nextStepId' = nextStepId,
        nextInvId' = nextInvId,
        unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
      }
    }
  }

  action rollbackGeneration = all {
    rollbackGenId >= 0,
    canRollback(swap, gens.get(activeGenId), gens.get(rollbackGenId), rollbackGenId),
    activeGenId' = rollbackGenId,
    rollbackGenId' = {
      val target = gens.get(rollbackGenId)
      val parentUsable = target.parentId >= 0 and canUseRollbackAnchor(gens.get(target.parentId))
      nextRollbackAnchor(target, parentUsable)
    },
    gens' = gens, swap' = swap, nextGenId' = nextGenId,
    steps' = steps, nextStepId' = nextStepId,
    invs' = invs, nextInvId' = nextInvId,
    unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
  }

  action beginReclaim = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    all {
      canBeginReclaim(g, activeGenId, rollbackGenId, swap, steps),
      gens' = gens.put(gid, { ...g, reclaiming: true }),
      activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
      invs' = invs, nextInvId' = nextInvId,
      unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  action finishReclaim = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    all {
      canFinishReclaim(g),
      gens' = gens.put(gid, { ...g, terminated: true }),
      activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
      invs' = invs, nextInvId' = nextInvId,
      unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  action attemptLiveEffect = {
    val invIdx = invs.indices()
    all {
      invIdx.size() > 0,
      nondet idx = invIdx.oneOf()
      val i = invs[idx]
      val g = gens.get(i.genId)
      val allowed = canApplyLiveEffect(i, g, steps)
      all {
        unauthorizedEffects' =
          if (allowed and (i.shadow or i.fenced or not(i.active) or not(g.committed)))
            unauthorizedEffects + 1
          else unauthorizedEffects,
        gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
        swap' = swap, nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
        invs' = invs, nextInvId' = nextInvId, unauthorizedCommits' = unauthorizedCommits,
      }
    }
  }

  // --- Seven Global Safety Invariants ---

  val TwoGateAdmissionInv =
    gens.keys().forall(gid => {
      val g = gens.get(gid)
      (g.committed implies (g.valid and g.capsSafe and g.preBootPassed and g.shadowPassed)) and
      (match swap {
        | Shadow(r) => r.candidateId == gid implies g.preBootPassed
        | _ => true
      })
    })

  val OriginAuthorizedCommitInv = unauthorizedCommits == 0

  val ActiveLiveInv = canUseRollbackAnchor(gens.get(activeGenId))

  val UnbrickableRollbackInv =
    canUseRollbackAnchor(gens.get(0)) and
    (activeGenId != 0 implies (rollbackGenId >= 0 and rollbackGenId != activeGenId and canUseRollbackAnchor(gens.get(rollbackGenId))))

  val RcuPinningInv =
    steps.indices().forall(i => {
      val g = gens.get(steps[i].genId)
      not(g.reclaiming) and not(g.terminated)
    })

  val SessionExclusionInv =
    steps.indices().forall(i =>
      steps.indices().forall(j =>
        steps[i].sessionId == steps[j].sessionId implies steps[i].stepId == steps[j].stepId
      )
    )

  val NoUnauthorizedEffectInv = unauthorizedEffects == 0

  val Safety =
    TwoGateAdmissionInv and
    OriginAuthorizedCommitInv and
    ActiveLiveInv and
    UnbrickableRollbackInv and
    RcuPinningInv and
    SessionExclusionInv and
    NoUnauthorizedEffectInv
}

module kernel {
  import kernel_base.*

  action step = any {
    stageGeneration,
    passPreBoot,
    beginShadow,
    passShadow,
    commitGeneration,
    abortSwap,
    startStep,
    abortStep,
    finishStep,
    rollbackGeneration,
    beginReclaim,
    finishReclaim,
    attemptLiveEffect,
  }
}
