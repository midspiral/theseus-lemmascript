// Negative control 8 (the exact P1 shadow-child-writes-live-after-promotion bug from review a816970):
// `buggyCommit` omits `fenceGenerationInvocations(invs, candId)` AND `buggyAttemptLiveEffect` checks
// the mutable `gen.committed` flag instead of the invocation's frozen `inv.mode == "live"`.
// A child spawned during shadow verification writes into live state after G1 commits!
// TLC must catch a `NoUnauthorizedLiveEffectInv` violation.
module effects_bug_shadow_leak {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val MAX_INVS = 3

  var gens: int -> GenRecord
  var swap: SwapPhase
  var invs: List[InvocationRecord]
  var nextInvokeId: int
  var badEffect: bool

  action init: bool = all {
    gens' = Map(
      0 -> {
        genId: 0, parentId: -1, wellFormed: true, capsSafe: true,
        shadowPassed: true, committed: true, reclaiming: false, terminated: false,
      },
      1 -> {
        genId: 1, parentId: 0, wellFormed: true, capsSafe: true,
        shadowPassed: false, committed: false, reclaiming: false, terminated: false,
      },
    ),
    swap' = Shadow({ candidateId: 1, originInvokeId: -1 }),
    invs' = [{
      invokeId: 1,
      parentId: -1,
      stepId: -1,
      genId: 1,
      mode: "shadow",
      ancestors: Set(1),
      active: true,
      fenced: false,
    }],
    nextInvokeId' = 2,
    badEffect' = false,
  }

  action spawnShadowChild: bool = {
    nondet parentIdx = invs.indices().oneOf()
    val parent = invs[parentIdx]
    val gen = gens.get(parent.genId)
    all {
      nextInvokeId <= MAX_INVS,
      canSpawnChildInvocation(parent, gen, []),
      gens' = gens,
      swap' = swap,
      invs' = invs.append({
        invokeId: nextInvokeId,
        parentId: parent.invokeId,
        stepId: -1,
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

  // BUG 1: promotes G1 WITHOUT fencing existing shadow invocations on G1!
  action buggyCommit: bool = {
    val cand = gens.get(1)
    all {
      SwapPhase_is_shadow(swap),
      gens' = gens.put(1, { ...cand, shadowPassed: true, committed: true }),
      swap' = Idle,
      invs' = invs,
      nextInvokeId' = nextInvokeId,
      badEffect' = badEffect,
    }
  }

  // BUG 2: authorizes live effects from mutable `gen.committed` instead of frozen `inv.mode == "live"`!
  action buggyAttemptLiveEffect: bool = {
    nondet idx = invs.indices().oneOf()
    val inv = invs[idx]
    val gen = gens.get(inv.genId)
    val buggyAllowed = inv.active and not(inv.fenced) and gen.committed
    all {
      gens' = gens,
      swap' = swap,
      invs' = invs,
      nextInvokeId' = nextInvokeId,
      badEffect' = (badEffect or (buggyAllowed and (inv.mode == "shadow"))),
    }
  }

  action step: bool = any {
    spawnShadowChild,
    buggyCommit,
    buggyAttemptLiveEffect,
  }

  val NoUnauthorizedLiveEffectInv = not(badEffect)
}
