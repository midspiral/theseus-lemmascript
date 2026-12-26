// Negative control 1: drops the RCU `countPinnedSteps(steps, g.genId) == 0` check
// from `terminateGeneration`. TLC must catch an `RcuPinningInv` violation.
module keel_bug_no_rcu {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val PROPOSE_CAP = "cap:propose-gen"
  pure val ROOT_CAP = "cap:root"
  pure val MAX_GENS = 4
  pure val MAX_STEPS = 3
  pure val SESSIONS = Set(1, 2)

  var gens: int -> GenRecord
  var nextGenId: int
  var activeGenId: int
  var swap: SwapPhase
  var steps: List[InFlightStep]
  var nextStepId: int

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

  pure def rollbackAnchorId(gs: int -> GenRecord, activeId: int): int =
    if (activeId.in(gs.keys())) gs.get(activeId).parentId else -1

  action init: bool = all {
    gens' = Map(0 -> bootstrapGen),
    nextGenId' = 1,
    activeGenId' = 0,
    swap' = Idle,
    steps' = [],
    nextStepId' = 1,
  }

  action stageValid: bool = all {
    nextGenId < MAX_GENS,
    SwapPhase_is_idle(swap),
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
    swap' = Staged({ candidateId: nextGenId, originInvokeId: -1 }),
    steps' = steps,
    nextStepId' = nextStepId,
  }

  action beginShadow: bool = {
    val cid = SwapPhase_candidateId(swap)
    all {
      SwapPhase_is_staged(swap),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = Shadow({ candidateId: cid, originInvokeId: -1 }),
      steps' = steps,
      nextStepId' = nextStepId,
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
      nextStepId' = nextStepId,
    }
  }

  action commitGen: bool = {
    val cid = SwapPhase_candidateId(swap)
    val cand = gens.get(cid)
    all {
      SwapPhase_is_shadow(swap),
      cand.shadowPassed,
      gens' = gens.put(cid, { ...cand, committed: true }),
      nextGenId' = nextGenId,
      activeGenId' = cid,
      swap' = Idle,
      steps' = steps,
      nextStepId' = nextStepId,
    }
  }

  action startStep: bool = all {
    nextStepId <= MAX_STEPS,
    gens' = gens,
    nextGenId' = nextGenId,
    activeGenId' = activeGenId,
    swap' = swap,
    steps' = steps.append({ stepId: nextStepId, sessionId: 1, genId: activeGenId, status: "running" }),
    nextStepId' = nextStepId + 1,
  }

  // BUG: omits `countPinnedSteps(steps, g.genId) == 0`!
  action buggyTerminateGeneration: bool = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    val rbId = rollbackAnchorId(gens, activeGenId)
    all {
      not(g.terminated),
      g.genId != activeGenId,
      g.genId != rbId,
      SwapPhase_is_idle(swap) or (SwapPhase_candidateId(swap) != g.genId),
      gens' = gens.put(gid, { ...g, terminated: true }),
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = steps,
      nextStepId' = nextStepId,
    }
  }

  action step: bool = any {
    stageValid,
    beginShadow,
    shadowPass,
    commitGen,
    startStep,
    buggyTerminateGeneration,
  }

  val RcuPinningInv =
    steps.indices().forall(i =>
      val gid = steps[i].genId
      gid.in(gens.keys()) and not(gens.get(gid).terminated)
    )
}
