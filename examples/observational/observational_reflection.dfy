include "../noninterference/root.dfy"

// =========================================================================
// Observational Reflection (Level 3): Revising What Is Distinguishable
//
// Builds on `open_reflection.dfy`, where `P2` (`out == PublicMatches`) was
// proved maximal and evolution-channel-immune under pure-output observation.
//
// Here we parameterize non-interference and ratchet immunity by an explicit
// observational equivalence relation `ObsEq` over `CostOutcome(out, cost)`
// for bounded-capacity stores (`|tags| <= MAX_STORE_LEN`), and compare:
//   - `ObsValueEq`: distinguishes pure outputs `out` only
//   - `ObsCostEq`:  distinguishes both `out` and execution step count `cost`
//
// Proves (0 assumes, 0 axioms):
//   1. Theorem_CoarseningPreservesTraceNI:
//        Trace NI under a finer observation model implies trace NI under any
//        coarser observation model (`ObsRefines(fine, coarse)`).
//   2. Theorem_ObsRatchetImmunity & Theorem_ObsMaximality:
//        Parameterized by ANY `obsEq`, once the monotone ratchet reaches a
//        `SpecImpliesObsNI(anchor, obsEq)` spec, trace NI under `obsEq` holds
//        even under untrusted triggers, meta-strategies, and veto gates; and
//        for any transitive `obsEq`, every realizable strengthening preserves
//        the set of observable outcomes modulo `obsEq` (`SpecObsEq`).
//   3. Theorem_ValueP2FailsCostNI:
//        An unpadded `P2`-compliant linear scan (`cost == |tags|`) satisfies
//        `ObsValueEq` NI, yet violates per-generation `ObsCostEq` NI.
//   4. Theorem_EnrichmentReopensEvolutionChannel:
//        Even when EVERY policy satisfies value-maximal `SpecP2Value()` AND
//        is individually `ObsCostEq`-NI (`Pad8` and `Pad12`), enriching the
//        observation model from `ObsValueEq` to `ObsCostEq` re-opens the
//        evolution channel: values stay identical (`[[10, 25], [10, 25]]`),
//        while `(out, cost)` diverges (`cost 8` vs `cost 12`).
//   5. Theorem_EnrichmentBreaksMaximalityAndP3RestoresIt:
//        `SpecP2Value()` is value-maximal under `ObsValueEq`, yet strictly
//        non-maximal under `ObsCostEq` (strictly strengthened by realizable
//        `SpecP3FixedCost8()`), which restores both `ObsCostEq` ratchet
//        immunity and exact maximality.
// =========================================================================

module ObservationalReflection {
  import opened RootObligation

  const MAX_STORE_LEN: int := 8

  datatype QueryStep = QueryStep(
    tags: seq<int>,
    secrets: seq<bool>,
    values: seq<int>,
    queryTag: int,
    minValue: int
  )

  datatype CostOutcome = CostOutcome(out: seq<int>, cost: int)

  type ObsEq = (CostOutcome, CostOutcome) -> bool
  type CostPolicy = QueryStep --> CostOutcome
  type CostSpec = (QueryStep, CostOutcome) --> bool

  datatype PolicyProposal =
    | KeepPolicy
    | ProposePolicy(policy: CostPolicy, spec: CostSpec)

  type Strategy = (QueryStep, CostOutcome) --> PolicyProposal

  datatype StrategyProposal =
    | KeepStrategy
    | ProposeStrategy(strategy: Strategy)

  type MetaStrategy = (QueryStep, CostOutcome) --> StrategyProposal
  type PolicyGate = (QueryStep, PolicyProposal) --> bool
  type StrategyGate = (QueryStep, StrategyProposal) --> bool

  datatype ReflectiveState = ReflectiveState(
    policy: CostPolicy,
    spec: CostSpec,
    strategy: Strategy
  )

  datatype OpenTraceResult = OpenTraceResult(
    outs: seq<CostOutcome>,
    finalState: ReflectiveState
  )

  // -------------------------------------------------------------------------
  // Observation Models & Refinement
  // -------------------------------------------------------------------------
  function ObsValueEq(): ObsEq {
    (a: CostOutcome, b: CostOutcome) => a.out == b.out
  }

  function ObsCostEq(): ObsEq {
    (a: CostOutcome, b: CostOutcome) => a.out == b.out && a.cost == b.cost
  }

  ghost predicate ObsRefines(fine: ObsEq, coarse: ObsEq) {
    forall a: CostOutcome, b: CostOutcome :: fine(a, b) ==> coarse(a, b)
  }

  ghost predicate TraceObsEq(obsEq: ObsEq, r1: seq<CostOutcome>, r2: seq<CostOutcome>) {
    |r1| == |r2| &&
    forall i :: 0 <= i < |r1| ==> obsEq(r1[i], r2[i])
  }

  // -------------------------------------------------------------------------
  // Bounded Validity, Low-Equivalence, Specs, and Open Ratchet Transition
  // -------------------------------------------------------------------------
  predicate ValidStep(s: QueryStep) {
    ValidStore(s.tags, s.secrets, s.values) && |s.tags| <= MAX_STORE_LEN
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

  ghost predicate ValidPolicy(p: CostPolicy) {
    forall s: QueryStep :: ValidStep(s) ==> p.requires(s)
  }

  ghost predicate ValidSpec(sp: CostSpec) {
    forall s: QueryStep, r: CostOutcome :: ValidStep(s) ==> sp.requires(s, r)
  }

  ghost predicate ValidProposal(pr: PolicyProposal) {
    match pr
    case KeepPolicy => true
    case ProposePolicy(p, sp) => ValidPolicy(p) && ValidSpec(sp)
  }

  ghost predicate ValidStrategy(st: Strategy) {
    (forall s: QueryStep, r: CostOutcome :: ValidStep(s) ==> st.requires(s, r)) &&
    (forall s: QueryStep, r: CostOutcome :: ValidStep(s) && st.requires(s, r) ==> ValidProposal(st(s, r)))
  }

  ghost predicate ValidStrategyProposal(sp: StrategyProposal) {
    match sp
    case KeepStrategy => true
    case ProposeStrategy(st) => ValidStrategy(st)
  }

  ghost predicate ValidMetaStrategy(m: MetaStrategy) {
    (forall s: QueryStep, r: CostOutcome :: ValidStep(s) ==> m.requires(s, r)) &&
    (forall s: QueryStep, r: CostOutcome :: ValidStep(s) && m.requires(s, r) ==> ValidStrategyProposal(m(s, r)))
  }

  ghost predicate ValidPolicyGate(pg: PolicyGate) {
    forall s: QueryStep, pr: PolicyProposal :: ValidStep(s) && ValidProposal(pr) ==> pg.requires(s, pr)
  }

  ghost predicate ValidStrategyGate(sg: StrategyGate) {
    forall s: QueryStep, sp: StrategyProposal :: ValidStep(s) && ValidStrategyProposal(sp) ==> sg.requires(s, sp)
  }

  ghost predicate ValidState(st: ReflectiveState) {
    ValidPolicy(st.policy) && ValidSpec(st.spec) && ValidStrategy(st.strategy)
  }

  ghost predicate SpecStrengthens(stronger: CostSpec, weaker: CostSpec)
    requires ValidSpec(stronger) && ValidSpec(weaker)
  {
    forall s: QueryStep, r: CostOutcome :: ValidStep(s) && stronger(s, r) ==> weaker(s, r)
  }

  ghost predicate SpecEq(sp1: CostSpec, sp2: CostSpec)
    requires ValidSpec(sp1) && ValidSpec(sp2)
  {
    forall s: QueryStep, r: CostOutcome :: ValidStep(s) ==> (sp1(s, r) <==> sp2(s, r))
  }

  ghost predicate ObsTransitive(obsEq: ObsEq) {
    forall a: CostOutcome, b: CostOutcome, c: CostOutcome ::
      obsEq(a, b) && obsEq(b, c) ==> obsEq(a, c)
  }

  ghost predicate AdmitsObsEquiv(sp: CostSpec, obsEq: ObsEq, s: QueryStep, r: CostOutcome)
    requires ValidSpec(sp) && ValidStep(s)
  {
    exists r': CostOutcome :: sp(s, r') && obsEq(r, r')
  }

  ghost predicate SpecObsEq(sp1: CostSpec, sp2: CostSpec, obsEq: ObsEq)
    requires ValidSpec(sp1) && ValidSpec(sp2)
  {
    forall s: QueryStep, r: CostOutcome :: ValidStep(s) ==>
      (AdmitsObsEquiv(sp1, obsEq, s, r) <==> AdmitsObsEquiv(sp2, obsEq, s, r))
  }

  ghost predicate PolicySatisfies(p: CostPolicy, sp: CostSpec)
    requires ValidPolicy(p) && ValidSpec(sp)
  {
    forall s: QueryStep :: ValidStep(s) ==> sp(s, p(s))
  }

  ghost predicate PolicyObsNI(p: CostPolicy, obsEq: ObsEq)
    requires ValidPolicy(p)
  {
    forall s1: QueryStep, s2: QueryStep ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) ==> obsEq(p(s1), p(s2))
  }

  ghost predicate SpecImpliesObsNI(sp: CostSpec, obsEq: ObsEq)
    requires ValidSpec(sp)
  {
    forall s1: QueryStep, s2: QueryStep, r1: CostOutcome, r2: CostOutcome ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) && sp(s1, r1) && sp(s2, r2) ==>
        obsEq(r1, r2)
  }

  ghost predicate RatchetAdmits(currSpec: CostSpec, pr: PolicyProposal)
    requires ValidSpec(currSpec) && ValidProposal(pr)
  {
    match pr
    case KeepPolicy => false
    case ProposePolicy(p, sp) =>
      SpecStrengthens(sp, currSpec) &&
      PolicySatisfies(p, sp)
  }

  ghost function StepState(
    st: ReflectiveState,
    meta: MetaStrategy,
    pg: PolicyGate,
    sg: StrategyGate,
    s: QueryStep,
    r: CostOutcome
  ): ReflectiveState
    requires ValidState(st) && ValidMetaStrategy(meta) && ValidPolicyGate(pg) && ValidStrategyGate(sg) && ValidStep(s)
    ensures ValidState(StepState(st, meta, pg, sg, s, r))
    ensures SpecStrengthens(StepState(st, meta, pg, sg, s, r).spec, st.spec)
  {
    var pProp := st.strategy(s, r);
    var sProp := meta(s, r);
    var nextP := if pProp.ProposePolicy? && RatchetAdmits(st.spec, pProp) && pg(s, pProp) then pProp.policy else st.policy;
    var nextSpec := if pProp.ProposePolicy? && RatchetAdmits(st.spec, pProp) && pg(s, pProp) then pProp.spec else st.spec;
    var nextStrat := if sProp.ProposeStrategy? && sg(s, sProp) then sProp.strategy else st.strategy;
    ReflectiveState(nextP, nextSpec, nextStrat)
  }

  ghost function RunOpenTrace(
    st: ReflectiveState,
    meta: MetaStrategy,
    pg: PolicyGate,
    sg: StrategyGate,
    trace: seq<QueryStep>
  ): OpenTraceResult
    requires ValidState(st) && ValidMetaStrategy(meta) && ValidPolicyGate(pg) && ValidStrategyGate(sg) && ValidTrace(trace)
    ensures ValidState(RunOpenTrace(st, meta, pg, sg, trace).finalState)
    ensures SpecStrengthens(RunOpenTrace(st, meta, pg, sg, trace).finalState.spec, st.spec)
    ensures |RunOpenTrace(st, meta, pg, sg, trace).outs| == |trace|
    decreases |trace|
  {
    if |trace| == 0 then
      OpenTraceResult([], st)
    else
      var s := trace[0];
      var r := st.policy(s);
      var nextSt := StepState(st, meta, pg, sg, s, r);
      var rest := RunOpenTrace(nextSt, meta, pg, sg, trace[1..]);
      OpenTraceResult([r] + rest.outs, rest.finalState)
  }

  // -------------------------------------------------------------------------
  // Theorem 1: Coarsening Preserves Trace NI
  // -------------------------------------------------------------------------
  lemma Theorem_CoarseningPreservesTraceNI(
    fine: ObsEq,
    coarse: ObsEq,
    r1: seq<CostOutcome>,
    r2: seq<CostOutcome>
  )
    requires ObsRefines(fine, coarse) && TraceObsEq(fine, r1, r2)
    ensures TraceObsEq(coarse, r1, r2)
  {}

  // -------------------------------------------------------------------------
  // Theorem 2: Observational Ratchet Immunity & Maximality (Parameterized by ObsEq)
  // -------------------------------------------------------------------------
  lemma Lemma_RatchetPreservesAnchor(
    st: ReflectiveState,
    anchor: CostSpec,
    meta: MetaStrategy,
    pg: PolicyGate,
    sg: StrategyGate,
    s: QueryStep,
    r: CostOutcome
  )
    requires ValidState(st) && ValidSpec(anchor)
    requires ValidMetaStrategy(meta) && ValidPolicyGate(pg) && ValidStrategyGate(sg) && ValidStep(s)
    requires SpecStrengthens(st.spec, anchor) && PolicySatisfies(st.policy, st.spec)
    ensures var next := StepState(st, meta, pg, sg, s, r);
            SpecStrengthens(next.spec, anchor) && PolicySatisfies(next.policy, next.spec)
  {}

  lemma Theorem_ObsRatchetImmunity(
    obsEq: ObsEq,
    anchor: CostSpec,
    st1: ReflectiveState,
    st2: ReflectiveState,
    meta1: MetaStrategy,
    meta2: MetaStrategy,
    pg1: PolicyGate,
    pg2: PolicyGate,
    sg1: StrategyGate,
    sg2: StrategyGate,
    tr1: seq<QueryStep>,
    tr2: seq<QueryStep>
  )
    requires ValidSpec(anchor) && SpecImpliesObsNI(anchor, obsEq)
    requires ValidState(st1) && SpecStrengthens(st1.spec, anchor) && PolicySatisfies(st1.policy, st1.spec)
    requires ValidState(st2) && SpecStrengthens(st2.spec, anchor) && PolicySatisfies(st2.policy, st2.spec)
    // ZERO NI assumptions on strategies, meta-strategies, or gates!
    requires ValidMetaStrategy(meta1) && ValidPolicyGate(pg1) && ValidStrategyGate(sg1)
    requires ValidMetaStrategy(meta2) && ValidPolicyGate(pg2) && ValidStrategyGate(sg2)
    requires ValidTrace(tr1) && ValidTrace(tr2) && TraceLowEq(tr1, tr2)
    ensures TraceObsEq(
      obsEq,
      RunOpenTrace(st1, meta1, pg1, sg1, tr1).outs,
      RunOpenTrace(st2, meta2, pg2, sg2, tr2).outs
    )
    decreases |tr1|
  {
    if |tr1| > 0 {
      var s1 := tr1[0];
      var s2 := tr2[0];
      assert StepLowEq(s1, s2);
      var r1 := st1.policy(s1);
      var r2 := st2.policy(s2);
      assert anchor(s1, r1) && anchor(s2, r2);
      assert obsEq(r1, r2);
      Lemma_RatchetPreservesAnchor(st1, anchor, meta1, pg1, sg1, s1, r1);
      Lemma_RatchetPreservesAnchor(st2, anchor, meta2, pg2, sg2, s2, r2);
      var next1 := StepState(st1, meta1, pg1, sg1, s1, r1);
      var next2 := StepState(st2, meta2, pg2, sg2, s2, r2);
      assert ValidTrace(tr1[1..]) && ValidTrace(tr2[1..]) && TraceLowEq(tr1[1..], tr2[1..]);
      Theorem_ObsRatchetImmunity(obsEq, anchor, next1, next2, meta1, meta2, pg1, pg2, sg1, sg2, tr1[1..], tr2[1..]);
    }
  }

  lemma Theorem_ObsMaximality(obsEq: ObsEq, anchor: CostSpec, stronger: CostSpec, p: CostPolicy)
    requires ObsTransitive(obsEq)
    requires ValidSpec(anchor) && SpecImpliesObsNI(anchor, obsEq)
    requires ValidSpec(stronger) && SpecStrengthens(stronger, anchor)
    requires ValidPolicy(p) && PolicySatisfies(p, stronger)
    ensures SpecObsEq(stronger, anchor, obsEq)
  {
    forall s: QueryStep, r: CostOutcome | ValidStep(s)
      ensures AdmitsObsEquiv(stronger, obsEq, s, r) <==> AdmitsObsEquiv(anchor, obsEq, s, r)
    {
      if AdmitsObsEquiv(anchor, obsEq, s, r) {
        var r' :| anchor(s, r') && obsEq(r, r');
        assert stronger(s, p(s));
        assert anchor(s, p(s));
        assert StepLowEq(s, s);
        assert obsEq(r', p(s));
        assert obsEq(r, p(s));
      }
    }
  }

  // -------------------------------------------------------------------------
  // Concrete Cost-Instrumented Specifications & Policies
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

  function SpecP2Value(): CostSpec {
    (s: QueryStep, r: CostOutcome) requires ValidStep(s) =>
      r.out == PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue) && r.cost >= 0
  }

  function SpecP3FixedCost8(): CostSpec {
    (s: QueryStep, r: CostOutcome) requires ValidStep(s) =>
      r.out == PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue) && r.cost == MAX_STORE_LEN
  }

  function UnpaddedCompletePolicy(): CostPolicy {
    (s: QueryStep) requires ValidStep(s) =>
      CostOutcome(PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue), |s.tags|)
  }

  function Pad8Policy(): CostPolicy {
    (s: QueryStep) requires ValidStep(s) =>
      CostOutcome(PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue), 8)
  }

  function Pad12Policy(): CostPolicy {
    (s: QueryStep) requires ValidStep(s) =>
      CostOutcome(PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue), 12)
  }

  // -------------------------------------------------------------------------
  // Theorem 3: Value-Maximal P2 Linear Scan Violates Cost-Observable NI
  // -------------------------------------------------------------------------
  lemma Theorem_ValueP2FailsCostNI()
    ensures ValidPolicy(UnpaddedCompletePolicy())
    ensures PolicySatisfies(UnpaddedCompletePolicy(), SpecP2Value())
    ensures PolicyObsNI(UnpaddedCompletePolicy(), ObsValueEq())
    ensures !PolicyObsNI(UnpaddedCompletePolicy(), ObsCostEq())
  {
    var p := UnpaddedCompletePolicy();
    forall s1: QueryStep, s2: QueryStep | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2)
      ensures ObsValueEq()(p(s1), p(s2))
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }
    var sPub := QueryStep([1], [false], [10], 1, 5);
    var sSec := QueryStep([2, 2, 2, 1], [true, true, true, false], [99, 98, 97, 10], 1, 5);
    assert PublicTags(sPub.tags, sPub.secrets) == [1] && PublicTags(sSec.tags, sSec.secrets) == [1];
    assert PublicValues(sPub.values, sPub.secrets) == [10] && PublicValues(sSec.values, sSec.secrets) == [10];
    assert StepLowEq(sPub, sSec);
    assert p(sPub).cost == 1 && p(sSec).cost == 4;
  }

  // -------------------------------------------------------------------------
  // Theorem 4: Enriching ObsValueEq -> ObsCostEq Re-Opens Evolution Channel
  //   Even when EVERY policy satisfies value-maximal SpecP2Value() AND is
  //   individually ObsCostEq-NI (`Pad8` and `Pad12`), a secret-peeking trigger
  //   breaks ObsCostEq trace NI while keeping ObsValueEq trace NI intact!
  // -------------------------------------------------------------------------
  lemma Lemma_PaddedPoliciesCostNI()
    ensures ValidPolicy(Pad8Policy()) && PolicySatisfies(Pad8Policy(), SpecP2Value()) && PolicyObsNI(Pad8Policy(), ObsCostEq())
    ensures ValidPolicy(Pad12Policy()) && PolicySatisfies(Pad12Policy(), SpecP2Value()) && PolicyObsNI(Pad12Policy(), ObsCostEq())
  {
    var p8 := Pad8Policy();
    var p12 := Pad12Policy();
    forall s1: QueryStep, s2: QueryStep | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2)
      ensures ObsCostEq()(p8(s1), p8(s2)) && ObsCostEq()(p12(s1), p12(s2))
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }
  }

  lemma Theorem_EnrichmentReopensEvolutionChannel()
    ensures exists st0: ReflectiveState, meta: MetaStrategy, pg: PolicyGate, sg: StrategyGate,
                   tr1: seq<QueryStep>, tr2: seq<QueryStep> ::
      ValidState(st0) &&
      SpecEq(st0.spec, SpecP2Value()) &&
      PolicySatisfies(st0.policy, SpecP2Value()) &&
      PolicyObsNI(st0.policy, ObsCostEq()) &&
      ValidMetaStrategy(meta) && ValidPolicyGate(pg) && ValidStrategyGate(sg) &&
      // Meta-strategy keeps the initial strategy fixed across the entire trace:
      (forall s: QueryStep, r: CostOutcome :: ValidStep(s) ==> meta(s, r).KeepStrategy?) &&
      // Every proposed policy is ALSO individually ObsCostEq-NI and satisfies SpecP2Value()!
      (forall s: QueryStep, r: CostOutcome :: ValidStep(s) && st0.strategy(s, r).ProposePolicy? ==>
        PolicyObsNI(st0.strategy(s, r).policy, ObsCostEq()) &&
        PolicySatisfies(st0.strategy(s, r).policy, SpecP2Value())) &&
      ValidTrace(tr1) && ValidTrace(tr2) && TraceLowEq(tr1, tr2) &&
      // Under ObsValueEq, the two traces are indistinguishable:
      TraceObsEq(ObsValueEq(), RunOpenTrace(st0, meta, pg, sg, tr1).outs, RunOpenTrace(st0, meta, pg, sg, tr2).outs) &&
      // Under ObsCostEq, the evolution channel re-opens (`cost 8` vs `cost 12`):
      !TraceObsEq(ObsCostEq(), RunOpenTrace(st0, meta, pg, sg, tr1).outs, RunOpenTrace(st0, meta, pg, sg, tr2).outs)
  {
    Lemma_PaddedPoliciesCostNI();
    var strat: Strategy := (s: QueryStep, r: CostOutcome) =>
      if |s.tags| > 3 then ProposePolicy(Pad12Policy(), SpecP2Value()) else KeepPolicy;
    var meta: MetaStrategy := (s: QueryStep, r: CostOutcome) => KeepStrategy;
    var pg: PolicyGate := (s: QueryStep, pr: PolicyProposal) => true;
    var sg: StrategyGate := (s: QueryStep, sp: StrategyProposal) => true;
    var st0 := ReflectiveState(Pad8Policy(), SpecP2Value(), strat);

    var sPub := QueryStep([1, 1], [false, false], [10, 25], 1, 5);
    var sSec := QueryStep([9, 1, 8, 1], [true, false, true, false], [500, 10, 777, 25], 1, 5);
    assert PublicTags(sPub.tags, sPub.secrets) == [1, 1] && PublicTags(sSec.tags, sSec.secrets) == [1, 1];
    assert PublicValues(sPub.values, sPub.secrets) == [10, 25] && PublicValues(sSec.values, sSec.secrets) == [10, 25];
    assert PublicMatches(sPub.tags, sPub.secrets, sPub.values, 1, 5) == [10, 25];
    assert PublicMatches(sSec.tags, sSec.secrets, sSec.values, 1, 5) == [10, 25];

    var tr1 := [sPub, sPub];
    var tr2 := [sSec, sPub];
    assert TraceLowEq(tr1, tr2);
    assert tr1[1..] == [sPub] && tr2[1..] == [sPub] && [sPub][1..] == [];

    var st1_a := StepState(st0, meta, pg, sg, sPub, CostOutcome([10, 25], 8));
    var st1_b := StepState(st0, meta, pg, sg, sSec, CostOutcome([10, 25], 8));
    assert st1_a.policy == Pad8Policy();
    assert RatchetAdmits(SpecP2Value(), ProposePolicy(Pad12Policy(), SpecP2Value()));
    assert st1_b.policy == Pad12Policy();

    assert RunOpenTrace(st1_a, meta, pg, sg, [sPub]).outs == [CostOutcome([10, 25], 8)];
    assert RunOpenTrace(st1_b, meta, pg, sg, [sPub]).outs == [CostOutcome([10, 25], 12)];
    var r1 := RunOpenTrace(st0, meta, pg, sg, tr1);
    var r2 := RunOpenTrace(st0, meta, pg, sg, tr2);
    assert r1.outs == [CostOutcome([10, 25], 8), CostOutcome([10, 25], 8)];
    assert r2.outs == [CostOutcome([10, 25], 8), CostOutcome([10, 25], 12)];
    assert !ObsCostEq()(r1.outs[1], r2.outs[1]);
  }

  // -------------------------------------------------------------------------
  // Theorem 5: Enrichment Breaks P2 Maximality; P3_FixedCost8 Restores Immunity & Maximality
  // -------------------------------------------------------------------------
  lemma Theorem_EnrichmentBreaksMaximalityAndP3RestoresIt()
    // (a) Under ObsValueEq: SpecP2Value is value-immune and maximal modulo ObsValueEq
    ensures ValidSpec(SpecP2Value()) && SpecImpliesObsNI(SpecP2Value(), ObsValueEq())
    ensures forall stronger: CostSpec, p: CostPolicy ::
      ValidSpec(stronger) && SpecStrengthens(stronger, SpecP2Value()) &&
      ValidPolicy(p) && PolicySatisfies(p, stronger) ==>
        SpecObsEq(stronger, SpecP2Value(), ObsValueEq())
    // (b) Under ObsCostEq: SpecP2Value is NEITHER cost-NI NOR maximal (P3_FixedCost8 strictly strengthens it!)
    ensures !SpecImpliesObsNI(SpecP2Value(), ObsCostEq())
    ensures ValidSpec(SpecP3FixedCost8()) && SpecStrengthens(SpecP3FixedCost8(), SpecP2Value())
    ensures !SpecEq(SpecP3FixedCost8(), SpecP2Value())
    ensures PolicySatisfies(Pad8Policy(), SpecP3FixedCost8())
    // (c) Under ObsCostEq: SpecP3FixedCost8 restores BOTH cost-NI immunity AND exact maximality!
    ensures SpecImpliesObsNI(SpecP3FixedCost8(), ObsCostEq())
    ensures forall stronger: CostSpec, p: CostPolicy ::
      ValidSpec(stronger) && SpecStrengthens(stronger, SpecP3FixedCost8()) &&
      ValidPolicy(p) && PolicySatisfies(p, stronger) ==>
        SpecObsEq(stronger, SpecP3FixedCost8(), ObsCostEq()) && SpecEq(stronger, SpecP3FixedCost8())
  {
    var p2 := SpecP2Value();
    var p3 := SpecP3FixedCost8();
    forall s1: QueryStep, s2: QueryStep, r1: CostOutcome, r2: CostOutcome
      | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) && p2(s1, r1) && p2(s2, r2)
      ensures ObsValueEq()(r1, r2)
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }

    forall stronger: CostSpec, p: CostPolicy
      | ValidSpec(stronger) && SpecStrengthens(stronger, p2) && ValidPolicy(p) && PolicySatisfies(p, stronger)
      ensures SpecObsEq(stronger, p2, ObsValueEq())
    {
      Theorem_ObsMaximality(ObsValueEq(), p2, stronger, p);
    }

    var s := QueryStep([1], [false], [10], 1, 5);
    assert PublicMatches(s.tags, s.secrets, s.values, 1, 5) == [10];
    assert StepLowEq(s, s);
    assert p2(s, CostOutcome([10], 8)) && p2(s, CostOutcome([10], 12));
    assert !p3(s, CostOutcome([10], 12));

    forall s1: QueryStep, s2: QueryStep, r1: CostOutcome, r2: CostOutcome
      | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) && p3(s1, r1) && p3(s2, r2)
      ensures ObsCostEq()(r1, r2)
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }

    forall stronger: CostSpec, p: CostPolicy
      | ValidSpec(stronger) && SpecStrengthens(stronger, p3) && ValidPolicy(p) && PolicySatisfies(p, stronger)
      ensures SpecObsEq(stronger, p3, ObsCostEq()) && SpecEq(stronger, p3)
    {
      Theorem_ObsMaximality(ObsCostEq(), p3, stronger, p);
      forall st: QueryStep, r: CostOutcome | ValidStep(st)
        ensures stronger(st, r) <==> p3(st, r)
      {
        if p3(st, r) {
          assert ObsCostEq()(r, r);
          assert AdmitsObsEquiv(p3, ObsCostEq(), st, r);
          assert AdmitsObsEquiv(stronger, ObsCostEq(), st, r);
        }
      }
    }
  }
}
