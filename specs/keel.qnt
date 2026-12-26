// Multi-actor concurrent protocol specification for Theseus ("keel").
// Imports verified contracts directly from `src/kernel/keel.ts` via `keel.contracts.qnt`.
// Models split-phase asynchronous Worker reclamation (`beginTerminateGeneration` /
// `completeTerminateGeneration`), same-session exclusion, stale-proposal rejection,
// AND origin-invocation authorization across asynchronous shadow verification.
module keel {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val PROPOSE_CAP = "cap:propose-gen"
  pure val ROOT_CAP = "cap:root"
  pure val MAX_GENS = 4       // Gen 0 (bootstrap) + up to 3 evolved generations (1, 2, 3)
  pure val MAX_STEPS = 3      // Up to 3 steps per trace (enough for concurrent 2-version pinning)
  pure val SESSIONS = Set(1, 2)

  // Finite capability profiles exercising: authorized non-root proposer vs unauthorized proposer,
  // and attenuated subset vs horizontal escalation vs root escalation.
  pure val PROPOSER_PROFILES = Set(
    Set("cap:propose-gen", "cap:fs-read"),
    Set("cap:fs-read"),
  )
  pure val REQUESTED_PROFILES = Set(
    Set("cap:fs-read"),
    Set("cap:fs-read", "cap:fs-write"),
    Set("cap:fs-read", "cap:root"),
  )

  var gens: int -> GenRecord
  var nextGenId: int
  var activeGenId: int
  var rollbackGenId: int
  var swap: SwapPhase
  var steps: List[InFlightStep]
  var invs: List[InvocationRecord]
  var nextStepId: int
  var logLen: int

  // Ghost safety-oracle flags (always true/false under sound contracts; tripped by contract mutations / bugs)
  var lastCommitOriginOk: bool
  var badTransition: bool

  pure def bootstrapGen: GenRecord = {
    genId: 0,
    parentId: -1,
    wellFormed: true,
    capsSafe: true,
    shadowPassed: true,
    committed: true,
    reclaiming: false,
    terminated: false,
  }

  pure def removeStepList(xs: List[InFlightStep], sid: int): List[InFlightStep] =
    xs.foldl([], (acc, s) => if (s.stepId == sid) acc else acc.append(s))

  pure def isOriginAuthorized(allInvs: List[InvocationRecord], allSteps: List[InFlightStep], originId: int): bool =
    (originId < 0) or allInvs.indices().exists(i =>
      val iv = allInvs[i]
      (iv.invokeId == originId) and
      iv.active and
      not(iv.fenced) and
      (iv.mode == "live") and
      ((iv.stepId < 0) or allSteps.indices().exists(j =>
        (allSteps[j].stepId == iv.stepId) and (allSteps[j].status == "running")
      ))
    )

  action init: bool = all {
    gens' = Map(0 -> bootstrapGen),
    nextGenId' = 1,
    activeGenId' = 0,
    rollbackGenId' = -1,
    swap' = Idle,
    steps' = [],
    invs' = [],
    nextStepId' = 1,
    logLen' = 0,
    lastCommitOriginOk' = true,
    badTransition' = false,
  }

  // 1. Stage a new candidate generation (either host-initiated `originInvokeId = -1` or
  //    invocation-initiated `originInvokeId >= 1`), with nondeterministic baseGenId, caps, wellFormedness.
  action stageGeneration: bool = {
    nondet originInvokeId = Set(-1).union(1.to(MAX_STEPS)).oneOf()
    val matchingInvs = invs.select(iv => iv.invokeId == originInvokeId)
    val originGenId = if (matchingInvs.length() > 0) matchingInvs[0].genId else activeGenId
    nondet hostBaseGenId = gens.keys().oneOf()
    val baseGenId = if (originInvokeId < 0) hostBaseGenId else originGenId
    nondet proposerCaps = PROPOSER_PROFILES.oneOf()
    nondet requestedCaps = REQUESTED_PROFILES.oneOf()
    nondet wellFormed = Set(true, false).oneOf()
    nondet capsSafe = canProposeCaps_valid(proposerCaps, requestedCaps, PROPOSE_CAP, ROOT_CAP).oneOf()
    val proposerAllowed = PROPOSE_CAP.in(proposerCaps)
    nondet allowed = canStageGeneration_valid(
      swap, baseGenId, activeGenId, originInvokeId, invs, steps, proposerAllowed, wellFormed, capsSafe
    ).oneOf()
    val expectedCapsSafe =
      PROPOSE_CAP.in(proposerCaps) and
      not(ROOT_CAP.in(requestedCaps)) and
      requestedCaps.forall(c => c.in(proposerCaps))
    val expectedOriginOk = isOriginAuthorized(invs, steps, originInvokeId)
    val trulySafe =
      SwapPhase_is_idle(swap) and
      (baseGenId == activeGenId) and
      expectedOriginOk and
      proposerAllowed and
      wellFormed and
      expectedCapsSafe
    all {
      nextGenId < MAX_GENS,
      allowed,
      val newGen: GenRecord = {
        genId: nextGenId,
        parentId: baseGenId,
        wellFormed: wellFormed,
        capsSafe: expectedCapsSafe,
        shadowPassed: false,
        committed: false,
        reclaiming: false,
        terminated: false,
      }
      all {
        gens' = gens.put(nextGenId, newGen),
        nextGenId' = nextGenId + 1,
        activeGenId' = activeGenId,
        rollbackGenId' = rollbackGenId,
        swap' = Staged({ candidateId: nextGenId, originInvokeId: originInvokeId }),
        steps' = steps,
        invs' = invs,
        nextStepId' = nextStepId,
        logLen' = logLen + 1,
        lastCommitOriginOk' = lastCommitOriginOk,
        badTransition' = (badTransition or not(trulySafe)),
      }
    }
  }

  // 2. Begin shadow replay / verification on a staged generation (preserving `originInvokeId`)
  action beginShadow: bool = {
    nondet candId = gens.keys().oneOf()
    nondet allowed = canBeginShadow_valid(swap, candId).oneOf()
    val originId = SwapPhase_originInvokeId(swap)
    val trulyAllowed = SwapPhase_is_staged(swap) and (SwapPhase_candidateId(swap) == candId)
    all {
      allowed,
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = Shadow({ candidateId: candId, originInvokeId: originId }),
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      logLen' = logLen,
      lastCommitOriginOk' = lastCommitOriginOk,
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  // 3. Shadow verification succeeds for the candidate in shadow phase
  action shadowPass: bool = {
    val candId = SwapPhase_candidateId(swap)
    all {
      SwapPhase_is_shadow(swap),
      candId.in(gens.keys()),
      not(gens.get(candId).shadowPassed),
      not(gens.get(candId).reclaiming),
      not(gens.get(candId).terminated),
      gens' = gens.put(candId, { ...gens.get(candId), shadowPassed: true }),
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = swap,
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      logLen' = logLen + 1,
      lastCommitOriginOk' = lastCommitOriginOk,
      badTransition' = badTransition,
    }
  }

  // 4. Atomically commit the shadow-verified candidate generation ONLY IF its originating
  //    invocation (when invocation-initiated) is STILL active, unfenced, live, on a running step!
  action commitGeneration: bool = {
    nondet candId = gens.keys().oneOf()
    val cand = gens.get(candId)
    nondet allowed = canCommitGeneration_valid(swap, cand, invs, steps).oneOf()
    val originId = SwapPhase_originInvokeId(swap)
    val originOk = isOriginAuthorized(invs, steps, originId)
    val trulyAllowed =
      SwapPhase_is_shadow(swap) and
      (SwapPhase_candidateId(swap) == cand.genId) and
      originOk and
      cand.wellFormed and
      cand.capsSafe and
      cand.shadowPassed and
      not(cand.committed) and
      not(cand.reclaiming) and
      not(cand.terminated)
    val nextInvs = fenceGenerationInvocations(invs, candId)
    all {
      allowed,
      fenceGenerationInvocations_ensures(invs, candId, nextInvs),
      gens' = gens.put(candId, { ...cand, committed: true }),
      nextGenId' = nextGenId,
      activeGenId' = candId,
      rollbackGenId' = activeGenId,
      swap' = Idle,
      steps' = steps,
      invs' = nextInvs,
      nextStepId' = nextStepId,
      logLen' = logLen + 1,
      lastCommitOriginOk' = (lastCommitOriginOk and originOk),
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  // 5. Abort a staged or shadow swap (e.g. shadow failure / timeout / crash / aborted origin)
  action abortSwap: bool = {
    nondet allowed = canAbortSwap_valid(swap).oneOf()
    val trulyAllowed = not(SwapPhase_is_idle(swap))
    all {
      allowed,
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = Idle,
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      logLen' = logLen + 1,
      lastCommitOriginOk' = lastCommitOriginOk,
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  // 6. Unbrickable rollback to the live rollback anchor (falls back to Gen 0 if parent is reclaiming or terminated)
  action rollbackGeneration: bool = {
    nondet targetId = gens.keys().oneOf()
    val activeGen = gens.get(activeGenId)
    val targetGen = gens.get(targetId)
    nondet allowed = canRollback_valid(swap, activeGen, targetGen, rollbackGenId).oneOf()
    val parentExists = targetGen.parentId.in(gens.keys())
    val parentRec = if (parentExists) gens.get(targetGen.parentId) else bootstrapGen
    nondet parentAnchorOk = canUseAsRollbackAnchor_valid(parentRec).oneOf()
    val parentUsable = parentExists and parentAnchorOk
    val nextRb = nextRollbackAnchor(targetGen, parentUsable)
    val trulyAllowed =
      SwapPhase_is_idle(swap) and
      (activeGen.genId != targetGen.genId) and
      (targetGen.genId == rollbackGenId) and
      (rollbackGenId >= 0) and
      targetGen.committed and
      not(targetGen.reclaiming) and
      not(targetGen.terminated) and
      targetGen.wellFormed and
      targetGen.capsSafe
    all {
      allowed,
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = targetId,
      rollbackGenId' = nextRb,
      swap' = Idle,
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      logLen' = logLen + 1,
      lastCommitOriginOk' = lastCommitOriginOk,
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  // 7. Start an agent effect step pinned to `activeGenId` and open its root live invocation.
  action startStep: bool = {
    nondet sessionId = SESSIONS.oneOf()
    val activeGen = gens.get(activeGenId)
    nondet allowed = canStartStep_valid(activeGen, steps, sessionId).oneOf()
    val trulyAllowed =
      activeGen.committed and
      not(activeGen.reclaiming) and
      not(activeGen.terminated) and
      activeGen.wellFormed and
      activeGen.capsSafe and
      (countSessionSteps(steps, sessionId) == 0)
    all {
      nextStepId <= MAX_STEPS,
      allowed,
      val newStep: InFlightStep = {
        stepId: nextStepId,
        sessionId: sessionId,
        genId: activeGenId,
        status: "running",
      }
      val newInv: InvocationRecord = {
        invokeId: nextStepId,
        parentId: -1,
        stepId: nextStepId,
        genId: activeGenId,
        mode: "live",
        ancestors: Set(nextStepId),
        active: true,
        fenced: false,
      }
      all {
        gens' = gens,
        nextGenId' = nextGenId,
        activeGenId' = activeGenId,
        rollbackGenId' = rollbackGenId,
        swap' = swap,
        steps' = steps.append(newStep),
        invs' = invs.append(newInv),
        nextStepId' = nextStepId + 1,
        logLen' = logLen + 1,
        lastCommitOriginOk' = lastCommitOriginOk,
        badTransition' = (badTransition or not(trulyAllowed)),
      }
    }
  }

  // 8. Cooperatively mark an in-flight step as aborting AND fence its invocations immediately.
  action abortStep: bool = {
    nondet idx = steps.indices().oneOf()
    val target = steps[idx]
    val nextSteps = markStepAborting(steps, target.stepId)
    val nextInvs = fenceStepInvocations(invs, target.stepId)
    all {
      steps.length() > 0,
      target.status == "running",
      markStepAborting_ensures(steps, target.stepId, nextSteps),
      fenceStepInvocations_ensures(invs, target.stepId, nextInvs),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = swap,
      steps' = nextSteps,
      invs' = nextInvs,
      nextStepId' = nextStepId,
      logLen' = logLen,
      lastCommitOriginOk' = lastCommitOriginOk,
      badTransition' = badTransition,
    }
  }

  // 9. Complete (or finish aborting) an in-flight step, fencing its invocation subtree and releasing its pin.
  action finishStep: bool = {
    nondet idx = steps.indices().oneOf()
    val target = steps[idx]
    val nextSteps = removeStepList(steps, target.stepId)
    val fencedInvs = fenceInvocationSubtree(invs, target.stepId)
    val nextInvs = fencedInvs.select(iv => iv.active)
    all {
      steps.length() > 0,
      removeStep_ensures(steps, target.stepId, nextSteps),
      fenceInvocationSubtree_ensures(invs, target.stepId, fencedInvs),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = swap,
      steps' = nextSteps,
      invs' = nextInvs,
      nextStepId' = nextStepId,
      logLen' = logLen + 1,
      lastCommitOriginOk' = lastCommitOriginOk,
      badTransition' = badTransition,
    }
  }

  // 10. Split-phase RCU reclamation (Phase 1 — synchronous control-plane reservation):
  //     marks `reclaiming = true` BEFORE async Worker shutdown yields to other actions!
  action beginTerminateGeneration: bool = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    nondet allowed = canBeginTerminateGeneration_valid(g, activeGenId, rollbackGenId, swap, steps).oneOf()
    val trulyAllowed =
      not(g.reclaiming) and
      not(g.terminated) and
      (g.genId != 0) and
      (g.genId != activeGenId) and
      (g.genId != rollbackGenId) and
      (SwapPhase_is_idle(swap) or (SwapPhase_candidateId(swap) != g.genId)) and
      steps.indices().forall(i => steps[i].genId != g.genId)
    all {
      allowed,
      gens' = gens.put(gid, { ...g, reclaiming: true }),
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = swap,
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      logLen' = logLen + 1,
      lastCommitOriginOk' = lastCommitOriginOk,
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  // 11. Split-phase RCU reclamation (Phase 2 — async Worker shutdown completion):
  //     interleaves arbitrarily with rollbacks, upgrades, and steps!
  action completeTerminateGeneration: bool = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    nondet allowed = canCompleteTerminateGeneration_valid(g).oneOf()
    val trulyAllowed = g.reclaiming and not(g.terminated)
    all {
      allowed,
      gens' = gens.put(gid, { ...g, reclaiming: false, terminated: true }),
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = swap,
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      logLen' = logLen + 1,
      lastCommitOriginOk' = lastCommitOriginOk,
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  action step: bool = any {
    stageGeneration,
    beginShadow,
    shadowPass,
    commitGeneration,
    abortSwap,
    rollbackGeneration,
    startStep,
    abortStep,
    finishStep,
    beginTerminateGeneration,
    completeTerminateGeneration,
  }

  // --- Global System Safety Invariants ---

  // I1. Active generation always exists, is committed, live (not reclaiming/terminated), well-formed, and capability-safe.
  val ActiveGenSoundInv =
    activeGenId.in(gens.keys()) and
    val ag = gens.get(activeGenId)
    ag.committed and not(ag.reclaiming) and not(ag.terminated) and ag.wellFormed and ag.capsSafe and ag.shadowPassed

  // I2. Unbrickable rollback: bootstrap keel (gen 0) is ALWAYS live (never reclaiming or terminated),
  //     and whenever activeGenId != 0, rollbackGenId points to a distinct committed, live, well-formed, caps-safe generation.
  val UnbrickableRollbackInv =
    0.in(gens.keys()) and not(gens.get(0).reclaiming) and not(gens.get(0).terminated) and
    ((activeGenId != 0) implies (
      rollbackGenId >= 0 and
      rollbackGenId != activeGenId and
      rollbackGenId.in(gens.keys()) and
      val rg = gens.get(rollbackGenId)
      rg.committed and not(rg.reclaiming) and not(rg.terminated) and rg.wellFormed and rg.capsSafe
    )) and
    ((activeGenId == 0) implies (rollbackGenId == -1))

  // I3. RCU 2-version pinning safety: EVERY in-flight step is pinned to a committed, live, well-formed, caps-safe generation.
  val RcuPinningInv =
    steps.indices().forall(i =>
      val gid = steps[i].genId
      gid.in(gens.keys()) and
      val g = gens.get(gid)
      g.committed and not(g.reclaiming) and not(g.terminated) and g.wellFormed and g.capsSafe
    )

  // I4. Shadow isolation & base freshness: any active staged/shadow swap points to an existing,
  //     uncommitted, live, well-formed, caps-safe candidate rooted on the current `activeGenId`.
  val SwapCandidateInv =
    not(SwapPhase_is_idle(swap)) implies (
      val cid = SwapPhase_candidateId(swap)
      cid.in(gens.keys()) and
      val cg = gens.get(cid)
      (cg.parentId == activeGenId) and
      not(cg.committed) and not(cg.reclaiming) and not(cg.terminated) and cg.wellFormed and cg.capsSafe
    )

  // I5. Monotone capability & well-formedness discipline across ALL committed generations.
  val CommittedSoundInv =
    gens.keys().forall(gid =>
      val g = gens.get(gid)
      g.committed implies (g.wellFormed and g.capsSafe and g.shadowPassed)
    )

  // I6. Same-session exclusion: at most ONE in-flight step per session across ALL generations simultaneously.
  val SessionExclusionInv =
    SESSIONS.forall(sid => countSessionSteps(steps, sid) <= 1)

  // I7. Reclaiming exclusivity: any generation undergoing async Worker shutdown is strictly disjoint
  //     from Gen 0, activeGenId, rollbackGenId, any swap candidate, and all pinned in-flight steps.
  val ReclaimingExclusiveInv =
    gens.keys().forall(gid =>
      val g = gens.get(gid)
      g.reclaiming implies (
        not(g.terminated) and
        (gid != 0) and
        (gid != activeGenId) and
        (gid != rollbackGenId) and
        (SwapPhase_is_idle(swap) or (SwapPhase_candidateId(swap) != gid)) and
        (countPinnedSteps(steps, gid) == 0)
      )
    )

  // I8. Origin-authorized commit: no generation ever commits on behalf of an aborted, fenced,
  //     or already-settled originating invocation.
  val OriginAuthorizedCommitInv = lastCommitOriginOk

  // I9. No contract-weakening / illegal transition ever fired.
  val NoBadTransitionInv = not(badTransition)

  // Combined safety invariant checked exhaustively by TLC and challenged by `lemmascript-quint mutate`.
  val KeelSafety =
    ActiveGenSoundInv and
    UnbrickableRollbackInv and
    RcuPinningInv and
    SwapCandidateInv and
    CommittedSoundInv and
    SessionExclusionInv and
    ReclaimingExclusiveInv and
    OriginAuthorizedCommitInv and
    NoBadTransitionInv
}
