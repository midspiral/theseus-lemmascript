// Negative control 4 (the exact P1 same-session concurrency race found during review):
// `startStep` omits `countSessionSteps(steps, sessionId) == 0`, allowing two overlapping turns
// in Session 1 across Gen 0 and Gen 1 to overwrite each other's transcript cell.
module keel_bug_session_race {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val MAX_GENS = 3
  pure val MAX_STEPS = 3
  pure val SESSIONS = Set(1, 2)

  var gens: int -> GenRecord
  var nextGenId: int
  var activeGenId: int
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

  action init: bool = all {
    gens' = Map(0 -> bootstrapGen),
    nextGenId' = 1,
    activeGenId' = 0,
    steps' = [],
    nextStepId' = 1,
  }

  action commitFreshGen: bool = all {
    nextGenId < MAX_GENS,
    gens' = gens.put(nextGenId, {
      genId: nextGenId,
      parentId: activeGenId,
      wellFormed: true,
      capsSafe: true,
      shadowPassed: true,
      committed: true,
      reclaiming: false,
      terminated: false,
    }),
    nextGenId' = nextGenId + 1,
    activeGenId' = nextGenId,
    steps' = steps,
    nextStepId' = nextStepId,
  }

  // BUG: omits `countSessionSteps(steps, sessionId) == 0`!
  action buggyStartStep: bool = {
    nondet sessionId = SESSIONS.oneOf()
    all {
      nextStepId <= MAX_STEPS,
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      steps' = steps.append({ stepId: nextStepId, sessionId: sessionId, genId: activeGenId, status: "running" }),
      nextStepId' = nextStepId + 1,
    }
  }

  action step: bool = any {
    commitFreshGen,
    buggyStartStep,
  }

  val SessionExclusionInv =
    SESSIONS.forall(sid => countSessionSteps(steps, sid) <= 1)
}
