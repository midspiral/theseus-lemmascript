// Negative Control 2: Omits `preBootPassed` check before spawning shadow Worker.
// Must VIOLATE `TwoGateAdmissionInv`!
module bug_skip_preboot {
  import kernel_contracts.* from "../src/kernel.contracts"
  import kernel_base.* from "./kernel"

  action buggyBeginShadow = match swap {
    | Staged(r) => {
        val c = gens.get(r.candidateId)
        all {
          // BUG: skips `c.preBootPassed`!
          c.valid and c.capsSafe and not(c.committed) and not(c.reclaiming) and not(c.terminated),
          swap' = Shadow(r),
          invs' = invs.append({
            invokeId: nextInvId, stepId: -1, genId: r.candidateId,
            shadow: true, active: true, fenced: false
          }),
          nextInvId' = nextInvId + 1,
          gens' = gens, activeGenId' = activeGenId, rollbackGenId' = rollbackGenId,
          nextGenId' = nextGenId, steps' = steps, nextStepId' = nextStepId,
          unauthorizedCommits' = unauthorizedCommits, unauthorizedEffects' = unauthorizedEffects,
        }
      }
    | _ => all { false, unchangedAll }
  }

  action step = any {
    stageGeneration,
    passPreBoot,
    buggyBeginShadow,
    passShadow,
    commitGeneration,
    abortSwap,
    startStep,
    finishStep,
    rollbackGeneration,
    beginReclaim,
    finishReclaim,
  }
}
