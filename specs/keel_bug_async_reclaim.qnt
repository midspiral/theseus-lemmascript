// Negative control 3 (the exact P1 async-reclaim race found during review):
// `rollbackGeneration` checks only `not(parent.terminated)` while ignoring `parent.reclaiming`.
// Interleaving: G0 -> G1 -> G2 -> G3 -> beginTerminate(G1) -> rollback(G3 -> G2) -> completeTerminate(G1)
// leaves G2 with a DEAD rollback anchor G1, violating `UnbrickableRollbackInv`.
module keel_bug_async_reclaim {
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

  action commitFreshGen: bool = all {
    nextGenId < MAX_GENS,
    SwapPhase_is_idle(swap),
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
    rollbackGenId' = activeGenId,
    swap' = Idle,
  }

  action beginTerminate: bool = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    all {
      not(g.reclaiming),
      not(g.terminated),
      gid != 0,
      gid != activeGenId,
      gid != rollbackGenId,
      gens' = gens.put(gid, { ...g, reclaiming: true }),
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = swap,
    }
  }

  action completeTerminate: bool = {
    nondet gid = gens.keys().oneOf()
    val g = gens.get(gid)
    all {
      g.reclaiming,
      not(g.terminated),
      gens' = gens.put(gid, { ...g, reclaiming: false, terminated: true }),
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      rollbackGenId' = rollbackGenId,
      swap' = swap,
    }
  }

  // BUG: checks `not(parent.terminated)` instead of `canUseAsRollbackAnchor(parent)` (misses `reclaiming`)!
  action buggyRollback: bool = {
    val targetId = rollbackGenId
    all {
      targetId >= 0,
      targetId.in(gens.keys()),
      val targetGen = gens.get(targetId)
      val parentAlive = targetGen.parentId.in(gens.keys()) and not(gens.get(targetGen.parentId).terminated)
      val nextRb = nextRollbackAnchor(targetGen, parentAlive)
      all {
        not(targetGen.terminated),
        gens' = gens,
        nextGenId' = nextGenId,
        activeGenId' = targetId,
        rollbackGenId' = nextRb,
        swap' = Idle,
      }
    }
  }

  action step: bool = any {
    commitFreshGen,
    beginTerminate,
    completeTerminate,
    buggyRollback,
  }

  val UnbrickableRollbackInv =
    0.in(gens.keys()) and not(gens.get(0).terminated) and
    ((activeGenId != 0) implies (
      rollbackGenId >= 0 and
      rollbackGenId.in(gens.keys()) and
      not(gens.get(rollbackGenId).terminated)
    ))
}
