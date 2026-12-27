// Negative Control 1: Omits commit-time origin authorization recheck.
// Must VIOLATE `OriginAuthorizedCommitInv` when an originating step aborts before commit!
module bug_aborted_commit {
  import kernel_contracts.* from "../src/kernel.contracts"
  import kernel_base.* from "./kernel"

  action buggyCommit = match swap {
    | Shadow(r) => {
        val c = gens.get(r.candidateId)
        val originOk = r.originInvokeId < 0 or isAuthorizedLive(invs, steps, r.originInvokeId)
        all {
          // BUG: omits `originOk` (the commit-time origin recheck from `canCommit`)!
          c.valid and c.capsSafe and c.preBootPassed and c.shadowPassed and not(c.committed) and not(c.reclaiming) and not(c.terminated),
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

  action step = any {
    stageGeneration,
    passPreBoot,
    beginShadow,
    passShadow,
    buggyCommit,
    abortSwap,
    startStep,
    abortStep,
    finishStep,
    rollbackGeneration,
    beginReclaim,
    finishReclaim,
  }
}
