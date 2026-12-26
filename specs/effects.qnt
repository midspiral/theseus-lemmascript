// Invocation Lifetime & Effect Authorization specification for Theseus ("effects").
// Shares the EXACT SAME verified contracts (`src/kernel/keel.contracts.qnt` emitted from
// `src/kernel/keel.ts`) as `specs/keel.qnt`, focusing exhaustively on the principle:
//
//   "Every host effect must belong to a still-authorized computation,
//    including at the instant an asynchronous effect commits."
//
// Models arbitrary-depth invocation trees (root -> child -> grandchild), `Promise.race`
// early settlement with structured subtree fencing, shadow probe roots and shadow children
// surviving across candidate promotion, nested `evolve.propose` racing, step aborts,
// and adversarial live-effect probes (`attemptLiveEffect`) against EVERY invocation record.
module effects {
  import keel_contracts.* from "../src/kernel/keel.contracts"

  pure val MAX_GENS = 2       // G0 (bootstrap) + G1 (candidate under shadow / promotion)
  pure val MAX_STEPS = 1      // Session 1 root turn (sufficient for deep trees & abort races)
  pure val MAX_INVS = 4       // Up to 4 invocations (e.g., root -> parent -> child + shadow probe)
  pure val SESSIONS = Set(1)

  var gens: int -> GenRecord
  var nextGenId: int
  var activeGenId: int
  var swap: SwapPhase
  var steps: List[InFlightStep]
  var nextStepId: int
  var invs: List[InvocationRecord]
  var nextInvokeId: int

  // Observable outcome of the last `attemptLiveEffect` probe (checked bit-for-bit by live Worker MBT)
  var lastEffectAllowed: bool

  // Ghost safety-oracle flags (always true/false under sound contracts; tripped by bugs / mutations)
  var lastCommitOriginOk: bool
  var badEffect: bool
  var badTransition: bool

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

  pure def removeStepList(xs: List[InFlightStep], sid: int): List[InFlightStep] =
    xs.foldl([], (acc, s) => if (s.stepId == sid) acc else acc.append(s))

  // Independent ground-truth authorization oracle over the ENTIRE ancestor chain & step table.
  pure def isTrulyAuthorizedLive(
    allInvs: List[InvocationRecord],
    allSteps: List[InFlightStep],
    inv: InvocationRecord,
  ): bool =
    inv.active and
    not(inv.fenced) and
    (inv.mode == "live") and
    allInvs.indices().forall(j =>
      (allInvs[j].invokeId.in(inv.ancestors)) implies (
        allInvs[j].active and not(allInvs[j].fenced) and (allInvs[j].mode == "live")
      )
    ) and
    ((inv.stepId < 0) or allSteps.indices().exists(k =>
      (allSteps[k].stepId == inv.stepId) and (allSteps[k].status == "running")
    ))

  action init: bool = all {
    gens' = Map(0 -> bootstrapGen),
    nextGenId' = 1,
    activeGenId' = 0,
    swap' = Idle,
    steps' = [],
    nextStepId' = 1,
    invs' = [],
    nextInvokeId' = 1,
    lastEffectAllowed' = false,
    lastCommitOriginOk' = true,
    badEffect' = false,
    badTransition' = false,
  }

  // 1. Start a live root turn on `activeGenId` (creates step + root live invocation).
  action startRootStep: bool = {
    val activeGen = gens.get(activeGenId)
    nondet allowed = canStartStep_valid(activeGen, steps, 1).oneOf()
    val trulyAllowed =
      activeGen.committed and
      not(activeGen.reclaiming) and
      not(activeGen.terminated) and
      activeGen.wellFormed and
      activeGen.capsSafe and
      (countSessionSteps(steps, 1) == 0)
    all {
      nextStepId <= MAX_STEPS,
      nextInvokeId <= MAX_INVS,
      allowed,
      val newStep: InFlightStep = {
        stepId: nextStepId,
        sessionId: 1,
        genId: activeGenId,
        status: "running",
      }
      val newInv: InvocationRecord = {
        invokeId: nextInvokeId,
        parentId: -1,
        stepId: nextStepId,
        genId: activeGenId,
        mode: "live",
        ancestors: Set(nextInvokeId),
        active: true,
        fenced: false,
      }
      all {
        gens' = gens,
        nextGenId' = nextGenId,
        activeGenId' = activeGenId,
        swap' = swap,
        steps' = steps.append(newStep),
        nextStepId' = nextStepId + 1,
        invs' = invs.append(newInv),
        nextInvokeId' = nextInvokeId + 1,
        lastEffectAllowed' = lastEffectAllowed,
        lastCommitOriginOk' = lastCommitOriginOk,
        badEffect' = badEffect,
        badTransition' = (badTransition or not(trulyAllowed)),
      }
    }
  }

  // 2. Spawn a nested child invocation (live child OR shadow child, arbitrary depth up to MAX_INVS).
  //    Enforces `canSpawnChildInvocation` and monotone `childEffectMode`.
  action spawnChildInvocation: bool = {
    nondet parentIdx = invs.indices().oneOf()
    val parent = invs[parentIdx]
    val gen = gens.get(parent.genId)
    nondet allowed = canSpawnChildInvocation_valid(parent, gen, steps).oneOf()
    val mode = childEffectMode(parent.mode, gen.committed)
    val trulyAllowed =
      parent.active and
      not(parent.fenced) and
      (parent.genId == gen.genId) and
      not(gen.reclaiming) and
      not(gen.terminated) and
      ((parent.stepId < 0) or (countRunningStep(steps, parent.stepId) > 0))
    all {
      invs.length() > 0,
      nextInvokeId <= MAX_INVS,
      allowed,
      childEffectMode_ensures(parent.mode, gen.committed, mode),
      val child: InvocationRecord = {
        invokeId: nextInvokeId,
        parentId: parent.invokeId,
        stepId: parent.stepId,
        genId: parent.genId,
        mode: mode,
        ancestors: parent.ancestors.union(Set(nextInvokeId)),
        active: true,
        fenced: false,
      }
      all {
        gens' = gens,
        nextGenId' = nextGenId,
        activeGenId' = activeGenId,
        swap' = swap,
        steps' = steps,
        nextStepId' = nextStepId,
        invs' = invs.append(child),
        nextInvokeId' = nextInvokeId + 1,
        lastEffectAllowed' = lastEffectAllowed,
        lastCommitOriginOk' = lastCommitOriginOk,
        badEffect' = badEffect,
        badTransition' = (badTransition or not(trulyAllowed)),
      }
    }
  }

  // 3. Early settlement of ANY active invocation (e.g. `Promise.race` winner returning before
  //    nested children finish). Must fence the entire descendant subtree atomically!
  action settleInvocationEarly: bool = {
    nondet idx = invs.indices().oneOf()
    val target = invs[idx]
    val nextInvs = fenceInvocationSubtree(invs, target.invokeId)
    all {
      invs.length() > 0,
      target.active,
      fenceInvocationSubtree_ensures(invs, target.invokeId, nextInvs),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = steps,
      nextStepId' = nextStepId,
      invs' = nextInvs,
      nextInvokeId' = nextInvokeId,
      lastEffectAllowed' = lastEffectAllowed,
      lastCommitOriginOk' = lastCommitOriginOk,
      badEffect' = badEffect,
      badTransition' = badTransition,
    }
  }

  // 4. Stage candidate G1 from host (-1) OR from ANY invocation (root, child, grandchild, shadow, fenced).
  action stageFromInvocation: bool = {
    nondet originInvokeId = Set(-1).union(1.to(MAX_INVS)).oneOf()
    val matching = invs.select(iv => iv.invokeId == originInvokeId)
    val baseGenId = if (matching.length() > 0) matching[0].genId else activeGenId
    nondet allowed = canStageGeneration_valid(
      swap, baseGenId, activeGenId, originInvokeId, invs, steps, true, true, true
    ).oneOf()
    val expectedOriginOk =
      (originInvokeId < 0) or
      invs.indices().exists(i =>
        (invs[i].invokeId == originInvokeId) and isTrulyAuthorizedLive(invs, steps, invs[i])
      )
    val trulyAllowed =
      SwapPhase_is_idle(swap) and (baseGenId == activeGenId) and expectedOriginOk
    all {
      nextGenId < MAX_GENS,
      allowed,
      val newGen: GenRecord = {
        genId: nextGenId,
        parentId: baseGenId,
        wellFormed: true,
        capsSafe: true,
        shadowPassed: false,
        committed: false,
        reclaiming: false,
        terminated: false,
      }
      all {
        gens' = gens.put(nextGenId, newGen),
        nextGenId' = nextGenId + 1,
        activeGenId' = activeGenId,
        swap' = Staged({ candidateId: nextGenId, originInvokeId: originInvokeId }),
        steps' = steps,
        nextStepId' = nextStepId,
        invs' = invs,
        nextInvokeId' = nextInvokeId,
        lastEffectAllowed' = lastEffectAllowed,
        lastCommitOriginOk' = lastCommitOriginOk,
        badEffect' = badEffect,
        badTransition' = (badTransition or not(trulyAllowed)),
      }
    }
  }

  // 5. Transition staged swap into shadow phase (preserving `originInvokeId`).
  action beginShadow: bool = {
    nondet candId = gens.keys().oneOf()
    nondet allowed = canBeginShadow_valid(swap, candId).oneOf()
    val originId = SwapPhase_originInvokeId(swap)
    val trulyAllowed = SwapPhase_is_staged(swap) and (SwapPhase_candidateId(swap) == candId)
    all {
      allowed,
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = Shadow({ candidateId: candId, originInvokeId: originId }),
      steps' = steps,
      nextStepId' = nextStepId,
      invs' = invs,
      nextInvokeId' = nextInvokeId,
      lastEffectAllowed' = lastEffectAllowed,
      lastCommitOriginOk' = lastCommitOriginOk,
      badEffect' = badEffect,
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  // 6. Launch a shadow verification root invocation on the uncommitted candidate generation.
  //    Shadow children can then spawn underneath it via `spawnChildInvocation`!
  action startShadowProbe: bool = {
    val candId = SwapPhase_candidateId(swap)
    val cand = gens.get(candId)
    val mode = childEffectMode("shadow", cand.committed)
    all {
      SwapPhase_is_shadow(swap),
      candId.in(gens.keys()),
      not(cand.reclaiming),
      not(cand.terminated),
      nextInvokeId <= MAX_INVS,
      childEffectMode_ensures("shadow", cand.committed, mode),
      val shadowRoot: InvocationRecord = {
        invokeId: nextInvokeId,
        parentId: -1,
        stepId: -1,
        genId: candId,
        mode: mode,
        ancestors: Set(nextInvokeId),
        active: true,
        fenced: false,
      }
      all {
        gens' = gens,
        nextGenId' = nextGenId,
        activeGenId' = activeGenId,
        swap' = swap,
        steps' = steps,
        nextStepId' = nextStepId,
        invs' = invs.append(shadowRoot),
        nextInvokeId' = nextInvokeId + 1,
        lastEffectAllowed' = lastEffectAllowed,
        lastCommitOriginOk' = lastCommitOriginOk,
        badEffect' = badEffect,
        badTransition' = badTransition,
      }
    }
  }

  // 7. Mark shadow verification passed for the candidate.
  action shadowPass: bool = {
    val candId = SwapPhase_candidateId(swap)
    all {
      SwapPhase_is_shadow(swap),
      candId.in(gens.keys()),
      not(gens.get(candId).shadowPassed),
      not(gens.get(candId).reclaiming),
      not(gens.get(candId).terminated),
      gens' = gens.put(candId, { ...gens.get(candId), shadowPassed: true }),
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = steps,
      nextStepId' = nextStepId,
      invs' = invs,
      nextInvokeId' = nextInvokeId,
      lastEffectAllowed' = lastEffectAllowed,
      lastCommitOriginOk' = lastCommitOriginOk,
      badEffect' = badEffect,
      badTransition' = badTransition,
    }
  }

  // 8. Commit candidate ONLY IF `originInvokeId` is STILL authorized at commit instant,
  //    AND fence all shadow invocations created on the candidate before promotion!
  action commitGeneration: bool = {
    nondet candId = gens.keys().oneOf()
    val cand = gens.get(candId)
    nondet allowed = canCommitGeneration_valid(swap, cand, invs, steps).oneOf()
    val originId = SwapPhase_originInvokeId(swap)
    val originOk =
      (originId < 0) or
      invs.indices().exists(i =>
        (invs[i].invokeId == originId) and isTrulyAuthorizedLive(invs, steps, invs[i])
      )
    val trulyAllowed =
      SwapPhase_is_shadow(swap) and
      (SwapPhase_candidateId(swap) == cand.genId) and
      originOk and
      cand.wellFormed and
      cand.capsSafe and
      cand.shadowPassed and
      not(cand.committed) and
      not(cand.reclaiming) and
      not(cand.terminated)
    val nextInvs = fenceGenerationInvocations(invs, candId)
    all {
      allowed,
      fenceGenerationInvocations_ensures(invs, candId, nextInvs),
      gens' = gens.put(candId, { ...cand, committed: true }),
      nextGenId' = nextGenId,
      activeGenId' = candId,
      swap' = Idle,
      steps' = steps,
      nextStepId' = nextStepId,
      invs' = nextInvs,
      nextInvokeId' = nextInvokeId,
      lastEffectAllowed' = lastEffectAllowed,
      lastCommitOriginOk' = (lastCommitOriginOk and originOk),
      badEffect' = badEffect,
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  // 9. Abort an active swap and fence all shadow invocations belonging to the candidate.
  action abortSwap: bool = {
    nondet allowed = canAbortSwap_valid(swap).oneOf()
    val candId = SwapPhase_candidateId(swap)
    val nextInvs = fenceGenerationInvocations(invs, candId)
    val trulyAllowed = not(SwapPhase_is_idle(swap))
    all {
      allowed,
      fenceGenerationInvocations_ensures(invs, candId, nextInvs),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = Idle,
      steps' = steps,
      nextStepId' = nextStepId,
      invs' = nextInvs,
      nextInvokeId' = nextInvokeId,
      lastEffectAllowed' = lastEffectAllowed,
      lastCommitOriginOk' = lastCommitOriginOk,
      badEffect' = badEffect,
      badTransition' = (badTransition or not(trulyAllowed)),
    }
  }

  // 10. Abort a running step: marks step aborting AND fences every invocation in the step.
  action abortStep: bool = {
    nondet idx = steps.indices().oneOf()
    val target = steps[idx]
    val nextSteps = markStepAborting(steps, target.stepId)
    val nextInvs = fenceStepInvocations(invs, target.stepId)
    all {
      steps.length() > 0,
      target.status == "running",
      markStepAborting_ensures(steps, target.stepId, nextSteps),
      fenceStepInvocations_ensures(invs, target.stepId, nextInvs),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = nextSteps,
      nextStepId' = nextStepId,
      invs' = nextInvs,
      nextInvokeId' = nextInvokeId,
      lastEffectAllowed' = lastEffectAllowed,
      lastCommitOriginOk' = lastCommitOriginOk,
      badEffect' = badEffect,
      badTransition' = badTransition,
    }
  }

  // 11. Finish a step: removes step and fences its entire root invocation subtree.
  action finishStep: bool = {
    nondet idx = steps.indices().oneOf()
    val target = steps[idx]
    val nextSteps = removeStepList(steps, target.stepId)
    val roots = invs.select(iv => (iv.stepId == target.stepId) and (iv.parentId == -1))
    val nextInvs = if (roots.length() > 0) fenceInvocationSubtree(invs, roots[0].invokeId) else invs
    all {
      steps.length() > 0,
      removeStep_ensures(steps, target.stepId, nextSteps),
      (roots.length() > 0) implies fenceInvocationSubtree_ensures(invs, roots[0].invokeId, nextInvs),
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = nextSteps,
      nextStepId' = nextStepId,
      invs' = nextInvs,
      nextInvokeId' = nextInvokeId,
      lastEffectAllowed' = lastEffectAllowed,
      lastCommitOriginOk' = lastCommitOriginOk,
      badEffect' = badEffect,
      badTransition' = badTransition,
    }
  }

  // 12. Adversarial live-effect probe (`cell.set` / `note.write`) from ANY invocation record
  //     (active, settled, fenced, orphaned grandchild, shadow child after promotion, aborted step).
  action attemptLiveEffect: bool = {
    nondet idx = invs.indices().oneOf()
    val inv = invs[idx]
    val gen = gens.get(inv.genId)
    nondet allowed = canApplyLiveEffect_valid(inv, gen, steps).oneOf()
    val trulyAllowed =
      isTrulyAuthorizedLive(invs, steps, inv) and
      gen.committed and
      not(gen.reclaiming) and
      not(gen.terminated) and
      gen.wellFormed and
      gen.capsSafe
    all {
      invs.length() > 0,
      gens' = gens,
      nextGenId' = nextGenId,
      activeGenId' = activeGenId,
      swap' = swap,
      steps' = steps,
      nextStepId' = nextStepId,
      invs' = invs,
      nextInvokeId' = nextInvokeId,
      lastEffectAllowed' = allowed,
      lastCommitOriginOk' = lastCommitOriginOk,
      badEffect' = (badEffect or (allowed and not(trulyAllowed))),
      badTransition' = (badTransition or (allowed != trulyAllowed)),
    }
  }

  action step: bool = any {
    startRootStep,
    spawnChildInvocation,
    settleInvocationEarly,
    stageFromInvocation,
    beginShadow,
    startShadowProbe,
    shadowPass,
    commitGeneration,
    abortSwap,
    abortStep,
    finishStep,
    attemptLiveEffect,
  }

  // --- Global Effect-Authorization & Invocation-Lifetime Invariants ---

  // E1. Ancestor-set closure: every invocation contains itself in `ancestors`, and every child
  //     inherits its parent's ancestor set, generation, and step.
  val AncestorClosureInv =
    invs.indices().forall(i =>
      val iv = invs[i]
      iv.invokeId.in(iv.ancestors) and
      ((iv.parentId >= 0) implies invs.indices().exists(p =>
        (invs[p].invokeId == iv.parentId) and
        invs[p].ancestors.subseteq(iv.ancestors) and
        (iv.genId == invs[p].genId) and
        (iv.stepId == invs[p].stepId)
      ))
    )

  // E2. Structured subtree fencing: whenever any ancestor is settled (`not(active)`) or fenced,
  //     EVERY descendant at any depth is ALSO fenced.
  val AncestorFenceClosedInv =
    invs.indices().forall(i =>
      val iv = invs[i]
      invs.indices().forall(a =>
        (invs[a].invokeId.in(iv.ancestors) and (not(invs[a].active) or invs[a].fenced))
          implies iv.fenced
      )
    )

  // E3. Monotone shadow discipline: no shadow invocation can EVER have a live descendant,
  //     and no shadow-root probe (`stepId < 0`) is ever live.
  val ShadowMonotonicInv =
    invs.indices().forall(i =>
      val iv = invs[i]
      ((iv.stepId < 0) implies (iv.mode == "shadow")) and
      invs.indices().forall(a =>
        (invs[a].invokeId.in(iv.ancestors) and (invs[a].mode == "shadow"))
          implies (iv.mode == "shadow")
      )
    )

  // E4. Shadow-to-live isolation across promotion: NO shadow invocation is ever authorized for
  //     a live effect, EVEN AFTER its generation has been promoted (`committed == true`).
  val NoAuthorizedShadowOnLiveGenInv =
    invs.indices().forall(i =>
      val iv = invs[i]
      (iv.mode == "shadow") implies not(canApplyLiveEffect(iv, gens.get(iv.genId), steps))
    )

  // E5. Origin-authorized commit: no generation commits after its proposing invocation
  //     (or any ancestor or owning step of that invocation) was fenced, settled, or aborted.
  val OriginAuthorizedCommitInv = lastCommitOriginOk

  // E6. Unified effect principle: NO live effect is ever authorized for an inactive, fenced,
  //     shadow, ancestor-fenced, or aborted-step invocation.
  val NoUnauthorizedLiveEffectInv = not(badEffect)

  // E7. No contract-weakening / illegal transition ever fired.
  val NoBadTransitionInv = not(badTransition)

  val EffectsSafety =
    AncestorClosureInv and
    AncestorFenceClosedInv and
    ShadowMonotonicInv and
    NoAuthorizedShadowOnLiveGenInv and
    OriginAuthorizedCommitInv and
    NoUnauthorizedLiveEffectInv and
    NoBadTransitionInv
}
