// Negative Control 3: Omits pinned-step check in `beginReclaim` (breaks RCU pinning).
// Must VIOLATE `RcuPinningInv`!
module bug_no_rcu {
  import kernel_contracts.* from "../src/kernel.contracts"
  import kernel_base.* from "./kernel"

  action buggyBeginReclaim = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    all {
      // BUG: omits `countPinnedSteps(steps, g.genId) == 0`!
      not(g.reclaiming) and not(g.terminated),
      gid != 0 and gid != activeGenId and gid != rollbackGenId,
      SwapPhase_is_idle(swap) or SwapPhase_candidateId(swap) != gid,
      gens' = gens.put(gid, { ...g, reclaiming: true }),
      activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
      swap' = swap, nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
      invs' = invs, nextInvId' = nextInvId,
      unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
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
    finishStep,
    rollbackGeneration,
    buggyBeginReclaim,
    finishReclaim,
  }
}
