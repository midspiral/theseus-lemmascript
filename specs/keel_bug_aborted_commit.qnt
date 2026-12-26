// Negative control 6 (the exact 7-step reviewer trace that exposed the narrow spec boundary):
//   startStep -> stageGeneration -> beginShadow -> abortStep -> finishStep -> shadowPass -> commitGeneration
// `buggyCommitGeneration` omits the `countAuthorizedLiveInvocation(invs, steps, swap.originInvokeId) > 0`
// check at commit time, allowing a cancelled turn's proposal to commit after abort!
// TLC must catch an `OriginAuthorizedCommitInv` violation.
module keel_bug_aborted_commit {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val MAX_GENS = 3
  pure val MAX_STEPS = 2

  var gens: int -> GenRecord
  var nextGenId: int
  var activeGenId: int
  var swap: SwapPhase
  var steps: List[InFlightStep]
  var invs: List[InvocationRecord]
  var nextStepId: int
  var lastCommitOriginOk: bool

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

  action init: bool = all {
    gens' = Map(0 -> bootstrapGen),
    nextGenId' = 1,
    activeGenId' = 0,
    swap' = Idle,
    steps' = [],
    invs' = [],
    nextStepId' = 1,
    lastCommitOriginOk' = true,
  }

  action startStep: bool = all {
    nextStepId <= MAX_STEPS,
    countSessionSteps(steps, 1) == 0,
    gens' = gens,
    nextGenId' = nextGenId,
    activeGenId' = activeGenId,
    swap' = swap,
    steps' = steps.append({ stepId: nextStepId, sessionId: 1, genId: activeGenId, status: "running" }),
    invs' = invs.append({
      invokeId: nextStepId,
      parentId: -1,
      stepId: nextStepId,
      genId: activeGenId,
      mode: "live",
      ancestors: Set(nextStepId),
      active: true,
      fenced: false,
    }),
    nextStepId' = nextStepId + 1,
    lastCommitOriginOk' = lastCommitOriginOk,
  }

  action stageFromStep: bool = {
    nondet idx = invs.indices().oneOf()
    val origin = invs[idx]
    all {
      invs.length() > 0,
      nextGenId < MAX_GENS,
      canStageGeneration(swap, origin.genId, activeGenId, origin.invokeId, invs, steps, true, true, true),
      gens' = gens.put(nextGenId, {
        genId: nextGenId,
        parentId: activeGenId,
        wellFormed: true,
        capsSafe: true,
        shadowPassed: false,
        committed: false,
        reclaiming: false,
        terminated: false,
      }),
      nextGenId' = nextGenId + 1,
      activeGenId' = activeGenId,
      swap' = Staged({ candidateId: nextGenId, originInvokeId: origin.invokeId }),
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      lastCommitOriginOk' = lastCommitOriginOk,
    }
  }

  action beginShadow: bool = {
    val cid = SwapPhase_candidateId(swap)
    val originId = SwapPhase_originInvokeId(swap)
    all {
      SwapPhase_is_staged(swap),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = Shadow({ candidateId: cid, originInvokeId: originId }),
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      lastCommitOriginOk' = lastCommitOriginOk,
    }
  }

  action abortStep: bool = {
    nondet idx = steps.indices().oneOf()
    val target = steps[idx]
    all {
      steps.length() > 0,
      target.status == "running",
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = markStepAborting(steps, target.stepId),
      invs' = fenceStepInvocations(invs, target.stepId),
      nextStepId' = nextStepId,
      lastCommitOriginOk' = lastCommitOriginOk,
    }
  }

  action finishStep: bool = {
    nondet idx = steps.indices().oneOf()
    val target = steps[idx]
    all {
      steps.length() > 0,
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = removeStepList(steps, target.stepId),
      invs' = fenceInvocationSubtree(invs, target.stepId).select(iv => iv.active),
      nextStepId' = nextStepId,
      lastCommitOriginOk' = lastCommitOriginOk,
    }
  }

  action shadowPass: bool = {
    val cid = SwapPhase_candidateId(swap)
    all {
      SwapPhase_is_shadow(swap),
      not(gens.get(cid).shadowPassed),
      gens' = gens.put(cid, { ...gens.get(cid), shadowPassed: true }),
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      lastCommitOriginOk' = lastCommitOriginOk,
    }
  }

  // BUG: omits checking `countAuthorizedLiveInvocation(invs, steps, originId) > 0`!
  action buggyCommitGeneration: bool = {
    val cid = SwapPhase_candidateId(swap)
    val originId = SwapPhase_originInvokeId(swap)
    val cand = gens.get(cid)
    val originOk = (originId < 0) or (countAuthorizedLiveInvocation(invs, steps, originId) > 0)
    all {
      SwapPhase_is_shadow(swap),
      cand.shadowPassed,
      gens' = gens.put(cid, { ...cand, committed: true }),
      nextGenId' = nextGenId,
      activeGenId' = cid,
      swap' = Idle,
      steps' = steps,
      invs' = invs,
      nextStepId' = nextStepId,
      lastCommitOriginOk' = (lastCommitOriginOk and originOk),
    }
  }

  action step: bool = any {
    startStep,
    stageFromStep,
    beginShadow,
    abortStep,
    finishStep,
    shadowPass,
    buggyCommitGeneration,
  }

  val OriginAuthorizedCommitInv = lastCommitOriginOk
}
