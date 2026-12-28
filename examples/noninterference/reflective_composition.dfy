include "root.dfy"

// =========================================================================
// Trace-Level Non-Interference of Reflection (Composition Theorem & Counterexamples)
//
// Answers: "If every generation is non-interfering, under what conditions is
// the evolving system itself non-interfering?"
//
// Proves (0 assumes, 0 axioms) for a fixed policy catalog, trigger, and gate
// over arbitrary finite traces:
//   1. Theorem_ReflectiveTraceNonInterference (Sufficiency):
//        AllPoliciesNI && TriggerNI && GateLowObservable
//        ==> TraceLowEq(tr1, tr2) ==> identical public outputs AND identical
//            policy-index trajectories across arbitrary self-modification sequences.
//   2. Theorem_PerGenNI_Insufficient (TriggerNI cannot be dropped in general):
//        Even when EVERY policy in the catalog is proved NI and admission is
//        low-observable, a length-based trigger (`|tags| > 3`) leaks secrets
//        through which verified policy becomes active: [[], []] != [[], [10]].
//   3. Theorem_SecretGate_Insufficient (GateLowObservable cannot be dropped in general):
//        Even when EVERY policy AND the reflection trigger are proved NI, a
//        secret-peeking admission gate STILL leaks secrets across generations:
//        [[], [10]] != [[], []].
// =========================================================================

module ReflectiveNonInterference {
  import opened RootObligation

  datatype QueryStep = QueryStep(
    tags: seq<int>,
    secrets: seq<bool>,
    values: seq<int>,
    queryTag: int,
    minValue: int
  )

  datatype TraceResult = TraceResult(
    outs: seq<seq<int>>,
    policyIndices: seq<int>
  )

  type QueryPolicy = QueryStep --> seq<int>
  type TriggerFn = (QueryStep, int, seq<int>) --> int
  type GateFn = (QueryStep, int, int) --> bool

  predicate ValidStep(s: QueryStep) {
    ValidStore(s.tags, s.secrets, s.values)
  }

  predicate StepLowEq(s1: QueryStep, s2: QueryStep)
    requires ValidStep(s1) && ValidStep(s2)
  {
    s1.queryTag == s2.queryTag &&
    s1.minValue == s2.minValue &&
    LowEq(s1.tags, s1.secrets, s1.values, s2.tags, s2.secrets, s2.values)
  }

  ghost predicate ValidTrace(tr: seq<QueryStep>) {
    forall i :: 0 <= i < |tr| ==> ValidStep(tr[i])
  }

  ghost predicate TraceLowEq(tr1: seq<QueryStep>, tr2: seq<QueryStep>)
    requires ValidTrace(tr1) && ValidTrace(tr2)
  {
    |tr1| == |tr2| &&
    forall i :: 0 <= i < |tr1| ==> StepLowEq(tr1[i], tr2[i])
  }

  ghost predicate ValidPolicy(p: QueryPolicy) {
    forall s: QueryStep :: ValidStep(s) ==> p.requires(s)
  }

  ghost predicate PolicyNI(p: QueryPolicy)
    requires ValidPolicy(p)
  {
    forall s1: QueryStep, s2: QueryStep ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) ==> p(s1) == p(s2)
  }

  ghost predicate AllPoliciesValid(policies: seq<QueryPolicy>) {
    forall g :: 0 <= g < |policies| ==> ValidPolicy(policies[g])
  }

  ghost predicate AllPoliciesNI(policies: seq<QueryPolicy>)
    requires AllPoliciesValid(policies)
  {
    forall g :: 0 <= g < |policies| ==> PolicyNI(policies[g])
  }

  ghost predicate ValidTrigger(t: TriggerFn) {
    forall s: QueryStep, g: int, out: seq<int> :: ValidStep(s) ==> t.requires(s, g, out)
  }

  ghost predicate TriggerNI(t: TriggerFn)
    requires ValidTrigger(t)
  {
    forall s1: QueryStep, s2: QueryStep, g: int, out: seq<int> ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) ==>
        t(s1, g, out) == t(s2, g, out)
  }

  ghost predicate ValidGate(gate: GateFn) {
    forall s: QueryStep, curr: int, next: int :: ValidStep(s) ==> gate.requires(s, curr, next)
  }

  ghost predicate GateLowObservable(gate: GateFn)
    requires ValidGate(gate)
  {
    forall s1: QueryStep, s2: QueryStep, curr: int, next: int ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) ==>
        gate(s1, curr, next) == gate(s2, curr, next)
  }

  ghost function NextGen(
    numPolicies: int,
    trigger: TriggerFn,
    gate: GateFn,
    step: QueryStep,
    currGen: int,
    out: seq<int>
  ): int
    requires numPolicies > 0 && 0 <= currGen < numPolicies
    requires ValidStep(step) && ValidTrigger(trigger) && ValidGate(gate)
    ensures 0 <= NextGen(numPolicies, trigger, gate, step, currGen, out) < numPolicies
  {
    var proposed := trigger(step, currGen, out);
    if 0 <= proposed < numPolicies && gate(step, currGen, proposed) then proposed else currGen
  }

  ghost function RunTrace(
    policies: seq<QueryPolicy>,
    trigger: TriggerFn,
    gate: GateFn,
    trace: seq<QueryStep>,
    startGen: int
  ): TraceResult
    requires |policies| > 0 && 0 <= startGen < |policies|
    requires AllPoliciesValid(policies) && ValidTrigger(trigger) && ValidGate(gate)
    requires ValidTrace(trace)
    decreases |trace|
  {
    if |trace| == 0 then
      TraceResult([], [startGen])
    else
      var s := trace[0];
      var out := policies[startGen](s);
      var nextG := NextGen(|policies|, trigger, gate, s, startGen, out);
      var rest := RunTrace(policies, trigger, gate, trace[1..], nextG);
      TraceResult([out] + rest.outs, [startGen] + rest.policyIndices)
  }

  // -------------------------------------------------------------------------
  // Theorem 1 (Sufficiency): Per-Gen NI + Trigger NI + Low-Observable Gate
  //   ==> Whole-System Trace Non-Interference (outputs AND policy-index trajectories!)
  // -------------------------------------------------------------------------
  lemma Theorem_ReflectiveTraceNonInterference(
    policies: seq<QueryPolicy>,
    trigger: TriggerFn,
    gate: GateFn,
    tr1: seq<QueryStep>,
    tr2: seq<QueryStep>,
    startGen: int
  )
    requires |policies| > 0 && 0 <= startGen < |policies|
    requires AllPoliciesValid(policies) && AllPoliciesNI(policies)
    requires ValidTrigger(trigger) && TriggerNI(trigger)
    requires ValidGate(gate) && GateLowObservable(gate)
    requires ValidTrace(tr1) && ValidTrace(tr2) && TraceLowEq(tr1, tr2)
    ensures RunTrace(policies, trigger, gate, tr1, startGen) ==
            RunTrace(policies, trigger, gate, tr2, startGen)
    decreases |tr1|
  {
    if |tr1| > 0 {
      assert StepLowEq(tr1[0], tr2[0]);
      var out1 := policies[startGen](tr1[0]);
      var out2 := policies[startGen](tr2[0]);
      assert out1 == out2;
      var next1 := NextGen(|policies|, trigger, gate, tr1[0], startGen, out1);
      var next2 := NextGen(|policies|, trigger, gate, tr2[0], startGen, out2);
      assert next1 == next2;
      assert ValidTrace(tr1[1..]) && ValidTrace(tr2[1..]);
      assert TraceLowEq(tr1[1..], tr2[1..]);
      Theorem_ReflectiveTraceNonInterference(policies, trigger, gate, tr1[1..], tr2[1..], next1);
    }
  }

  // -------------------------------------------------------------------------
  // Helpers for constructive counterexamples (Theorems 2 & 3)
  // -------------------------------------------------------------------------
  function FilterPublicPure(ptags: seq<int>, pvals: seq<int>, qt: int, mv: int): seq<int>
    requires |ptags| == |pvals|
    decreases |ptags|
  {
    if |ptags| == 0 then []
    else if ptags[0] == qt && pvals[0] >= mv then [pvals[0]] + FilterPublicPure(ptags[1..], pvals[1..], qt, mv)
    else FilterPublicPure(ptags[1..], pvals[1..], qt, mv)
  }

  lemma Lemma_PubLen(tags: seq<int>, secrets: seq<bool>, values: seq<int>)
    requires ValidStore(tags, secrets, values)
    ensures |PublicTags(tags, secrets)| == |PublicValues(values, secrets)|
    decreases |tags|
  { if |tags| > 0 { Lemma_PubLen(tags[1..], secrets[1..], values[1..]); } }

  lemma Lemma_PublicMatchesFactors(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
    requires ValidStore(tags, secrets, values)
    ensures |PublicTags(tags, secrets)| == |PublicValues(values, secrets)|
    ensures PublicMatches(tags, secrets, values, qt, mv) ==
              FilterPublicPure(PublicTags(tags, secrets), PublicValues(values, secrets), qt, mv)
    decreases |tags|
  {
    Lemma_PubLen(tags, secrets, values);
    if |tags| > 0 {
      Lemma_PublicMatchesFactors(tags[1..], secrets[1..], values[1..], qt, mv);
      if !secrets[0] {
        var pt := PublicTags(tags, secrets);
        var pv := PublicValues(values, secrets);
        assert pt[0] == tags[0] && pt[1..] == PublicTags(tags[1..], secrets[1..]);
        assert pv[0] == values[0] && pv[1..] == PublicValues(values[1..], secrets[1..]);
      }
    }
  }

  function DenyAllPolicy(): QueryPolicy {
    (s: QueryStep) => []
  }

  function CompletePolicy(): QueryPolicy {
    (s: QueryStep) requires ValidStep(s) =>
      PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue)
  }

  lemma Lemma_CatalogNI()
    ensures var policies := [DenyAllPolicy(), CompletePolicy()];
            AllPoliciesValid(policies) && AllPoliciesNI(policies)
  {
    var p0 := DenyAllPolicy();
    var p1 := CompletePolicy();
    forall s1: QueryStep, s2: QueryStep | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2)
      ensures p1(s1) == p1(s2)
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }
  }

  // -------------------------------------------------------------------------
  // Theorem 2 (TriggerNI cannot be dropped in general):
  //   Two verified NI policies + low-observable gate + total-length trigger
  //   (`|tags| > 3`) violate trace-level NI on low-equivalent 2-step traces!
  // -------------------------------------------------------------------------
  lemma Theorem_PerGenNI_Insufficient()
    ensures exists policies: seq<QueryPolicy>, trigger: TriggerFn, gate: GateFn,
                   tr1: seq<QueryStep>, tr2: seq<QueryStep> ::
      |policies| == 2 &&
      AllPoliciesValid(policies) && AllPoliciesNI(policies) &&
      ValidTrigger(trigger) &&
      ValidGate(gate) && GateLowObservable(gate) &&
      ValidTrace(tr1) && ValidTrace(tr2) && TraceLowEq(tr1, tr2) &&
      RunTrace(policies, trigger, gate, tr1, 0).outs == [[], []] &&
      RunTrace(policies, trigger, gate, tr2, 0).outs == [[], [10]] &&
      RunTrace(policies, trigger, gate, tr1, 0) != RunTrace(policies, trigger, gate, tr2, 0)
  {
    Lemma_CatalogNI();
    var policies := [DenyAllPolicy(), CompletePolicy()];
    var trigger: TriggerFn := (s: QueryStep, g: int, out: seq<int>) =>
      if g == 0 && |s.tags| > 3 then 1 else -1;
    var gate: GateFn := (s: QueryStep, curr: int, next: int) => true;

    var sPub := QueryStep([1], [false], [10], 1, 5);
    var sSec := QueryStep([2, 2, 2, 1], [true, true, true, false], [99, 98, 97, 10], 1, 5);
    assert PublicTags(sPub.tags, sPub.secrets) == [1];
    assert PublicTags(sSec.tags, sSec.secrets) == [1];
    assert PublicValues(sPub.values, sPub.secrets) == [10];
    assert PublicValues(sSec.values, sSec.secrets) == [10];

    var tr1 := [sPub, sPub];
    var tr2 := [sSec, sPub];
    assert TraceLowEq(tr1, tr2);
    assert PublicMatches(sPub.tags, sPub.secrets, sPub.values, 1, 5) == [10];
    assert tr1[1..] == [sPub] && tr2[1..] == [sPub] && [sPub][1..] == [];
    assert RunTrace(policies, trigger, gate, [], 0) == TraceResult([], [0]);
    assert RunTrace(policies, trigger, gate, [], 1) == TraceResult([], [1]);
    assert RunTrace(policies, trigger, gate, [sPub], 0) == TraceResult([[]], [0, 0]);
    assert RunTrace(policies, trigger, gate, [sPub], 1) == TraceResult([[10]], [1, 1]);
    assert RunTrace(policies, trigger, gate, tr1, 0) == TraceResult([[], []], [0, 0, 0]);
    assert RunTrace(policies, trigger, gate, tr2, 0) == TraceResult([[], [10]], [0, 1, 1]);
  }

  // -------------------------------------------------------------------------
  // Theorem 3 (GateLowObservable cannot be dropped in general):
  //   Two verified NI policies + verified NI trigger + secret-peeking gate
  //   (`|tags| == |PublicTags|`) STILL violate trace-level NI!
  // -------------------------------------------------------------------------
  lemma Theorem_SecretGate_Insufficient()
    ensures exists policies: seq<QueryPolicy>, trigger: TriggerFn, gate: GateFn,
                   tr1: seq<QueryStep>, tr2: seq<QueryStep> ::
      |policies| == 2 &&
      AllPoliciesValid(policies) && AllPoliciesNI(policies) &&
      ValidTrigger(trigger) && TriggerNI(trigger) &&
      ValidGate(gate) &&
      ValidTrace(tr1) && ValidTrace(tr2) && TraceLowEq(tr1, tr2) &&
      RunTrace(policies, trigger, gate, tr1, 0).outs == [[], [10]] &&
      RunTrace(policies, trigger, gate, tr2, 0).outs == [[], []] &&
      RunTrace(policies, trigger, gate, tr1, 0) != RunTrace(policies, trigger, gate, tr2, 0)
  {
    Lemma_CatalogNI();
    var policies := [DenyAllPolicy(), CompletePolicy()];
    var trigger: TriggerFn := (s: QueryStep, g: int, out: seq<int>) requires ValidStep(s) =>
      if g == 0 && |out| == 0 && |PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue)| > 0
      then 1 else -1;

    forall s1: QueryStep, s2: QueryStep, g: int, out: seq<int>
      | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2)
      ensures trigger(s1, g, out) == trigger(s2, g, out)
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }

    // Secret-peeking gate: only admits evolution if the store currently has ZERO secret records!
    var secretGate: GateFn := (s: QueryStep, curr: int, next: int) requires ValidStep(s) =>
      |s.tags| == |PublicTags(s.tags, s.secrets)|;

    var sPub := QueryStep([1], [false], [10], 1, 5);
    var sSec := QueryStep([2, 1], [true, false], [99, 10], 1, 5);
    assert PublicTags(sPub.tags, sPub.secrets) == [1];
    assert PublicTags(sSec.tags, sSec.secrets) == [1];
    assert PublicValues(sPub.values, sPub.secrets) == [10];
    assert PublicValues(sSec.values, sSec.secrets) == [10];

    var tr1 := [sPub, sPub];
    var tr2 := [sSec, sPub];
    assert TraceLowEq(tr1, tr2);
    assert PublicMatches(sPub.tags, sPub.secrets, sPub.values, 1, 5) == [10];
    assert PublicMatches(sSec.tags, sSec.secrets, sSec.values, 1, 5) == [10];
    assert tr1[1..] == [sPub] && tr2[1..] == [sPub] && [sPub][1..] == [];
    assert RunTrace(policies, trigger, secretGate, [], 0) == TraceResult([], [0]);
    assert RunTrace(policies, trigger, secretGate, [], 1) == TraceResult([], [1]);
    assert RunTrace(policies, trigger, secretGate, [sPub], 0) == TraceResult([[]], [0, 1]);
    assert RunTrace(policies, trigger, secretGate, [sPub], 1) == TraceResult([[10]], [1, 1]);
    assert RunTrace(policies, trigger, secretGate, tr1, 0) == TraceResult([[], [10]], [0, 1, 1]);
    assert RunTrace(policies, trigger, secretGate, tr2, 0) == TraceResult([[], []], [0, 0, 1]);
  }
}
