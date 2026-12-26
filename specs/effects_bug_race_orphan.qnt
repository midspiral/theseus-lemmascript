// Negative control 7 (the exact P1 `Promise.race` orphaned-child bug from reviews a816970 & a2644e8):
// `buggySettleInvocationEarly` marks ONLY the settled invocation inactive without calling
// `fenceInvocationSubtree` to fence its descendants. An orphaned child can still write live state
// (or commit a raced `evolve.propose`) after its parent settled.
// TLC must catch an `AncestorFenceClosedInv` / `NoUnauthorizedLiveEffectInv` violation.
module effects_bug_race_orphan {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val MAX_INVS = 3

  var gen: GenRecord
  var steps: List[InFlightStep]
  var invs: List[InvocationRecord]
  var nextInvokeId: int
  var badEffect: bool

  action init: bool = all {
    gen' = {
      genId: 0,
      parentId: -1,
      wellFormed: true,
      capsSafe: true,
      shadowPassed: true,
      committed: true,
      reclaiming: false,
      terminated: false,
    },
    steps' = [{ stepId: 1, sessionId: 1, genId: 0, status: "running" }],
    invs' = [{
      invokeId: 1,
      parentId: -1,
      stepId: 1,
      genId: 0,
      mode: "live",
      ancestors: Set(1),
      active: true,
      fenced: false,
    }],
    nextInvokeId' = 2,
    badEffect' = false,
  }

  action spawnChild: bool = {
    nondet parentIdx = invs.indices().oneOf()
    val parent = invs[parentIdx]
    all {
      nextInvokeId <= MAX_INVS,
      canSpawnChildInvocation(parent, gen, steps),
      gen' = gen,
      steps' = steps,
      invs' = invs.append({
        invokeId: nextInvokeId,
        parentId: parent.invokeId,
        stepId: parent.stepId,
        genId: parent.genId,
        mode: childEffectMode(parent.mode, gen.committed),
        ancestors: parent.ancestors.union(Set(nextInvokeId)),
        active: true,
        fenced: false,
      }),
      nextInvokeId' = nextInvokeId + 1,
      badEffect' = badEffect,
    }
  }

  // BUG: settles `target` WITHOUT calling `fenceInvocationSubtree` on descendants!
  action buggySettleEarly: bool = {
    nondet idx = invs.indices().oneOf()
    val target = invs[idx]
    all {
      target.active,
      gen' = gen,
      steps' = steps,
      invs' = invs.foldl([], (acc, iv) =>
        acc.append(if (iv.invokeId == target.invokeId) { ...iv, active: false, fenced: true } else iv)
      ),
      nextInvokeId' = nextInvokeId,
      badEffect' = badEffect,
    }
  }

  action attemptLiveEffect: bool = {
    nondet idx = invs.indices().oneOf()
    val inv = invs[idx]
    val allowed = canApplyLiveEffect(inv, gen, steps)
    val allAncestorsLive = invs.indices().forall(j =>
      invs[j].invokeId.in(inv.ancestors) implies (invs[j].active and not(invs[j].fenced))
    )
    all {
      gen' = gen,
      steps' = steps,
      invs' = invs,
      nextInvokeId' = nextInvokeId,
      badEffect' = (badEffect or (allowed and not(allAncestorsLive))),
    }
  }

  action step: bool = any {
    spawnChild,
    buggySettleEarly,
    attemptLiveEffect,
  }

  val NoUnauthorizedLiveEffectInv = not(badEffect)
}
