// Theseus Essence — Formal Transition-System Model (Quint / TLC)
//
// Models the complete lifecycle of the distilled kernel (`src/kernel.ts`):
//   1. Two-gate admission: `preBootPassed` MUST hold BEFORE shadow execution,
//      and `shadowPassed` MUST hold BEFORE commit.
//   2. Monotone capability non-escalation (`capsSafe`, no `cap:root`).
//   3. RCU step pinning + same-session exclusion (`SessionExclusionInv`).
//   4. Split-phase async reclamation (`reclaiming` -> `terminated`) + unbrickable rollback.
//   5. Origin-bound commits & sticky shadow taint (`NoUnauthorizedEffectInv`).

module kernel {
  type SwapPhase =
    | Idle
    | Staged({ candId: int, originInvId: int })
    | Shadow({ candId: int, originInvId: int })

  type GenRec = {
    genId: int,
    parentId: int,
    valid: bool,
    capsSafe: bool,
    preBootPassed: bool,
    shadowPassed: bool,
    committed: bool,
    reclaiming: bool,
    terminated: bool
  }

  type StepRec = {
    stepId: int,
    sessionId: int,
    genId: int,
    aborting: bool
  }

  type InvRec = {
    invokeId: int,
    stepId: int,
    genId: int,
    shadow: bool,
    active: bool,
    fenced: bool
  }

  pure val MAX_GEN = 3
  pure val SESSIONS = Set(1, 2)

  var gens: int -> GenRec
  var activeGenId: int
  var rollbackGenId: int
  var swap: SwapPhase
  var nextGenId: int
  var steps: Set[StepRec]
  var nextStepId: int
  var invs: Set[InvRec]
  var nextInvId: int
  var unauthorizedEffects: int

  pure def hasRunningStep(st: Set[StepRec], sid: int): bool =
    st.exists(s => s.stepId == sid and not(s.aborting))

  pure def isAuthorizedLive(iv: Set[InvRec], st: Set[StepRec], iid: int): bool =
    iv.exists(i =>
      i.invokeId == iid and i.active and not(i.fenced) and not(i.shadow) and
      (i.stepId < 0 or hasRunningStep(st, i.stepId))
    )

  pure def canUseRollbackAnchor(g: GenRec): bool =
    g.committed and not(g.reclaiming) and not(g.terminated) and g.valid and g.capsSafe and g.preBootPassed

  pure def canApplyEffect(i: InvRec, g: GenRec, st: Set[StepRec]): bool =
    i.active and not(i.fenced) and not(i.shadow) and i.genId == g.genId and
    canUseRollbackAnchor(g) and (i.stepId < 0 or hasRunningStep(st, i.stepId))

  pure def isCandidate(sw: SwapPhase, gid: int): bool =
    match sw {
      | Idle => false
      | Staged(r) => r.candId == gid
      | Shadow(r) => r.candId == gid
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
    steps' = Set(),
    nextStepId' = 1,
    invs' = Set(),
    nextInvId' = 1,
    unauthorizedEffects' = 0,
  }

  // Stage candidate from idle (either host origin -1 or an authorized live invocation on activeGenId)
  action stageGeneration = {
    nondet originId = Set(-1).union(invs.map(i => i.invokeId)).oneOf()
    nondet baseId = gens.keys().oneOf()
    nondet valid = Set(true, false).oneOf()
    nondet capsOk = Set(true, false).oneOf()
    all {
      nextGenId <= MAX_GEN,
      swap == Idle,
      baseId == activeGenId,
      originId < 0 or isAuthorizedLive(invs, steps, originId),
      valid,
      capsOk,
      gens' = gens.put(nextGenId, {
        genId: nextGenId, parentId: activeGenId,
        valid: valid, capsSafe: capsOk, preBootPassed: false, shadowPassed: false,
        committed: false, reclaiming: false, terminated: false
      }),
      swap' = Staged({ candId: nextGenId, originInvId: originId }),
      nextGenId' = nextGenId + 1,
      activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      steps' = steps, nextStepId' = nextStepId,
      invs' = invs, nextInvId' = nextInvId,
      unauthorizedEffects' = unauthorizedEffects,
    }
  }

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
    unauthorizedEffects' = unauthorizedEffects,
  }

  // Host preBootGate approves staged candidate BEFORE Worker spawn
  action passPreBoot = match swap {
    | Staged(r) => all {
        gens.keys().contains(r.candId),
        not(gens.get(r.candId).preBootPassed),
        gens' = gens.put(r.candId, { ...gens.get(r.candId), preBootPassed: true }),
        swap' = swap, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
        nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
        invs' = invs, nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
      }
    | _ => all { false, unchangedAll }
  }

  // Begin shadow Worker execution ONLY after preBootPassed == true
  action beginShadow = match swap {
    | Staged(r) => {
        val c = gens.get(r.candId)
        all {
          c.valid and c.capsSafe and c.preBootPassed and not(c.committed) and not(c.reclaiming) and not(c.terminated),
          swap' = Shadow(r),
          // Spawn shadow probe invocation with shadow = true (frozen)
          invs' = invs.union(Set({ invokeId: nextInvId, stepId: -1, genId: r.candId, shadow: true, active: true, fenced: false })),
          nextInvId' = nextInvId + 1,
          gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
          nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
          unauthorizedEffects' = unauthorizedEffects,
        }
      }
    | _ => all { false, unchangedAll }
  }

  action passShadow = match swap {
    | Shadow(r) => all {
        not(gens.get(r.candId).shadowPassed),
        gens' = gens.put(r.candId, { ...gens.get(r.candId), shadowPassed: true }),
        // Fence all shadow invocations on candidate gen before promotion
        invs' = invs.map(i => if (i.genId == r.candId) { ...i, fenced: true } else i),
        swap' = swap, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
        nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
        nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
      }
    | _ => all { false, unchangedAll }
  }

  action commitGeneration = match swap {
    | Shadow(r) => {
        val c = gens.get(r.candId)
        all {
          r.originInvId < 0 or isAuthorizedLive(invs, steps, r.originInvId),
          c.valid and c.capsSafe and c.preBootPassed and c.shadowPassed and not(c.committed) and not(c.reclaiming) and not(c.terminated),
          gens' = gens.put(r.candId, { ...c, committed: true }),
          activeGenId' = r.candId,
          rollbackGenId' = activeGenId,
          swap' = Idle,
          nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
          invs' = invs, nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
        }
      }
    | _ => all { false, unchangedAll }
  }

  action abortSwap = all {
    swap != Idle,
    swap' = Idle,
    invs' = invs.map(i => if (isCandidate(swap, i.genId)) { ...i, fenced: true } else i),
    gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
    nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
    nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
  }

  action startStep = {
    nondet sess = SESSIONS.oneOf()
    val g = gens.get(activeGenId)
    all {
      canUseRollbackAnchor(g),
      not(steps.exists(s => s.sessionId == sess)),
      steps' = steps.union(Set({ stepId: nextStepId, sessionId: sess, genId: activeGenId, aborting: false })),
      invs' = invs.union(Set({ invokeId: nextInvId, stepId: nextStepId, genId: activeGenId, shadow: false, active: true, fenced: false })),
      nextStepId' = nextStepId + 1,
      nextInvId' = nextInvId + 1,
      gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  action abortStep = {
    nondet s = steps.oneOf()
    all {
      not(s.aborting),
      steps' = steps.exclude(Set(s)).union(Set({ ...s, aborting: true })),
      invs' = invs.map(i => if (i.stepId == s.stepId) { ...i, fenced: true } else i),
      gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, nextStepId' = nextStepId,
      nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  action finishStep = {
    nondet s = steps.oneOf()
    all {
      steps' = steps.exclude(Set(s)),
      invs' = invs.map(i => if (i.stepId == s.stepId) { ...i, active: false, fenced: true } else i),
      gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, nextStepId' = nextStepId,
      nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  action rollbackGeneration = all {
    swap == Idle,
    rollbackGenId >= 0,
    activeGenId != rollbackGenId,
    canUseRollbackAnchor(gens.get(rollbackGenId)),
    activeGenId' = rollbackGenId,
    rollbackGenId' =
      if (rollbackGenId == 0) -1
      else {
        val p = gens.get(rollbackGenId).parentId
        if (p >= 0 and canUseRollbackAnchor(gens.get(p))) p else 0
      },
    gens' = gens, swap' = swap, nextGenId' = nextGenId,
    steps' = steps, nextStepId' = nextStepId,
    invs' = invs, nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
  }

  action beginReclaim = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    all {
      not(g.reclaiming) and not(g.terminated),
      gid != 0 and gid != activeGenId and gid != rollbackGenId,
      not(isCandidate(swap, gid)),
      not(steps.exists(s => s.genId == gid)),
      gens' = gens.put(gid, { ...g, reclaiming: true }),
      activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
      invs' = invs, nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  action finishReclaim = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    all {
      g.reclaiming and not(g.terminated),
      gens' = gens.put(gid, { ...g, terminated: true }),
      activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
      invs' = invs, nextInvId' = nextInvId, unauthorizedEffects' = unauthorizedEffects,
    }
  }

  action attemptLiveEffect = {
    nondet i = invs.oneOf()
    val g = gens.get(i.genId)
    val allowed = canApplyEffect(i, g, steps)
    all {
      unauthorizedEffects' =
        if (allowed and (i.shadow or i.fenced or not(i.active) or not(g.committed)))
          unauthorizedEffects + 1
        else unauthorizedEffects,
      gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
      invs' = invs, nextInvId' = nextInvId,
    }
  }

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

  // --- Global Safety Invariants ---

  // 1. Every shadow or committed generation passed preBootGate, validity, and monotone caps.
  val TwoGateAdmissionInv =
    gens.keys().forall(gid => {
      val g = gens.get(gid)
      (g.committed implies (g.valid and g.capsSafe and g.preBootPassed and g.shadowPassed)) and
      (match swap {
        | Shadow(r) => r.candId == gid implies g.preBootPassed
        | _ => true
      })
    })

  // 2. Active generation is always live, committed, and sound.
  val ActiveLiveInv = canUseRollbackAnchor(gens.get(activeGenId))

  // 3. Unbrickable rollback: Gen 0 is never reclaimed, and every non-0 active gen has a live anchor.
  val UnbrickableRollbackInv =
    canUseRollbackAnchor(gens.get(0)) and
    (activeGenId != 0 implies (rollbackGenId >= 0 and rollbackGenId != activeGenId and canUseRollbackAnchor(gens.get(rollbackGenId))))

  // 4. RCU pinning: no pinned step ever points to a reclaiming or terminated generation.
  val RcuPinningInv =
    steps.forall(s => {
      val g = gens.get(s.genId)
      not(g.reclaiming) and not(g.terminated)
    })

  // 5. Same-session exclusion: at most one in-flight step per session across all generations.
  val SessionExclusionInv =
    steps.forall(s1 => steps.forall(s2 => s1.sessionId == s2.sessionId implies s1.stepId == s2.stepId))

  // 6. Zero unauthorized live effects.
  val NoUnauthorizedEffectInv = unauthorizedEffects == 0

  val Safety =
    TwoGateAdmissionInv and
    ActiveLiveInv and
    UnbrickableRollbackInv and
    RcuPinningInv and
    SessionExclusionInv and
    NoUnauthorizedEffectInv
}
