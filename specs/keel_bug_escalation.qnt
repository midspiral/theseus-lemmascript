// Negative control 2: drops the monotone capability non-escalation guard on
// `stageGeneration`. TLC must catch a `CommittedSoundInv` violation.
module keel_bug_escalation {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val PROPOSE_CAP = "cap:propose-gen"
  pure val ROOT_CAP = "cap:root"
  pure val MAX_GENS = 3

  pure val PROPOSER_CAPS = Set("cap:propose-gen", "cap:fs-read")
  pure val REQUESTED_PROFILES = Set(
    Set("cap:fs-read"),
    Set("cap:fs-read", "cap:fs-write"),
    Set("cap:fs-read", "cap:root"),
  )

  var gens: int -> GenRecord
  var nextGenId: int
  var activeGenId: int
  var swap: SwapPhase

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
    swap' = Idle,
  }

  // BUG: skips checking `canProposeCaps(PROPOSER_CAPS, requestedCaps, PROPOSE_CAP, ROOT_CAP)`!
  action buggyStageGeneration: bool = {
    nondet requestedCaps = REQUESTED_PROFILES.oneOf()
    val actuallySafe = canProposeCaps(PROPOSER_CAPS, requestedCaps, PROPOSE_CAP, ROOT_CAP)
    all {
      nextGenId < MAX_GENS,
      SwapPhase_is_idle(swap),
      gens' = gens.put(nextGenId, {
        genId: nextGenId,
        parentId: activeGenId,
        wellFormed: true,
        capsSafe: actuallySafe,
        shadowPassed: false,
        committed: false,
        reclaiming: false,
        terminated: false,
      }),
      nextGenId' = nextGenId + 1,
      activeGenId' = activeGenId,
      swap' = Staged({ candidateId: nextGenId, originInvokeId: -1 }),
    }
  }

  action beginShadow: bool = {
    val cid = SwapPhase_candidateId(swap)
    all {
      SwapPhase_is_staged(swap),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = Shadow({ candidateId: cid, originInvokeId: -1 }),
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
    }
  }

  // Also commits without checking `capsSafe` (trusting staging)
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
    }
  }

  action step: bool = any {
    buggyStageGeneration,
    beginShadow,
    shadowPass,
    commitGen,
  }

  val CommittedSoundInv =
    gens.keys().forall(gid =>
      val g = gens.get(gid)
      g.committed implies (g.wellFormed and g.capsSafe and g.shadowPassed)
    )
}
