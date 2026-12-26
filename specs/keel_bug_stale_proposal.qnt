// Negative control 5 (the exact P1 stale-proposal-after-rollback bug found during review):
// `stageGeneration` omits `baseGenId == activeGenId`, so a turn pinned to G1 can commit G2
// built from G1's blueprint AFTER a rollback to G0 — silently resurrecting rolled-back state.
module keel_bug_stale_proposal {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val MAX_GENS = 4

  var gens: int -> GenRecord
  var nextGenId: int
  var activeGenId: int
  var rollbackGenId: int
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
    rollbackGenId' = -1,
    swap' = Idle,
  }

  // BUG: accepts ANY existing `baseGenId` without checking `baseGenId == activeGenId`!
  action buggyStageFromBase: bool = {
    nondet baseGenId = gens.keys().oneOf()
    all {
      nextGenId < MAX_GENS,
      SwapPhase_is_idle(swap),
      gens' = gens.put(nextGenId, {
        genId: nextGenId,
        parentId: baseGenId,
        wellFormed: true,
        capsSafe: true,
        shadowPassed: true,
        committed: false,
        reclaiming: false,
        terminated: false,
      }),
      nextGenId' = nextGenId + 1,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = Shadow({ candidateId: nextGenId, originInvokeId: -1 }),
    }
  }

  action commitGen: bool = {
    val cid = SwapPhase_candidateId(swap)
    val cand = gens.get(cid)
    all {
      SwapPhase_is_shadow(swap),
      gens' = gens.put(cid, { ...cand, committed: true }),
      nextGenId' = nextGenId,
      activeGenId' = cid,
      rollbackGenId' = activeGenId,
      swap' = Idle,
    }
  }

  action rollback: bool = {
    val targetId = rollbackGenId
    all {
      SwapPhase_is_idle(swap),
      targetId >= 0,
      targetId.in(gens.keys()),
      val targetGen = gens.get(targetId)
      val parentAlive = targetGen.parentId.in(gens.keys()) and not(gens.get(targetGen.parentId).terminated)
      val nextRb = nextRollbackAnchor(targetGen, parentAlive)
      all {
        gens' = gens,
        nextGenId' = nextGenId,
        activeGenId' = targetId,
        rollbackGenId' = nextRb,
        swap' = Idle,
      }
    }
  }

  action step: bool = any {
    buggyStageFromBase,
    commitGen,
    rollback,
  }

  val SwapCandidateInv =
    not(SwapPhase_is_idle(swap)) implies (
      val cid = SwapPhase_candidateId(swap)
      cid.in(gens.keys()) and (gens.get(cid).parentId == activeGenId)
    )
}
