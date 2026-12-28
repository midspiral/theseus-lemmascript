include "root.dfy"

// =========================================================================
// Open-Ended Reflective Non-Interference:
//   Unbounded Policy Synthesis, Self-Modifying Strategies, and Ratchet Immunity
//
// Drops the fixed-catalog, fixed-trigger, and fixed-spec assumptions of
// `reflective_composition.dfy`. Policies, specifications, and reflection
// strategies are arbitrary open-ended functions over `QueryStep`, compared
// by extensional equivalence rather than finite indices.
//
// Proves (0 assumes, 0 axioms):
//   1. Theorem_OpenReflectiveTraceNI (Open-Ended Composition):
//        Across arbitrary finite traces where the system synthesizes new
//        policies, monotonically strengthens specs, and rewrites its own
//        reflection strategy: initial NI + Ratchet + MetaStrategyNI +
//        low-observable extensional gates ==> identical public output traces
//        AND extensionally equivalent final (policy, spec, strategy) states.
//   2. Theorem_MetaTriggerLeak (Second-Order Evolution Side Channel):
//        Even when EVERY policy is proved PolicyNI, EVERY first-order trigger
//        is proved StrategyNI, and admission gates are low-observable, a
//        secret-dependent meta-strategy choosing between two verified triggers
//        leaks secrets on step 3: [[], [], [10]] != [[], [], [10, 25]].
//   3. Theorem_RatchetClosesEvolutionChannel (Ratchet Immunity):
//        Once the active specification satisfies SpecDeterministic && SpecImpliesNI,
//        monotone specification ratcheting permanently eliminates behavioral
//        latitude: even with arbitrarily secret-peeking strategies, meta-strategies,
//        open-ended code synthesis, and secret-peeking veto gates, public output
//        traces remain provably non-interfering forever!
//   4. Theorem_P2RatchetImmune & Theorem_P1HasLatitude:
//        Instantiates Ratchet Immunity directly on P2 (`out == PublicMatches`),
//        and proves P1 retains latitude (explaining why host rollback P2 -> P1
//        re-opens the evolution side channel).
// =========================================================================

module OpenReflectiveNonInterference {
  import opened RootObligation

  datatype QueryStep = QueryStep(
    tags: seq<int>,
    secrets: seq<bool>,
    values: seq<int>,
    queryTag: int,
    minValue: int
  )

  type QueryPolicy = QueryStep --> seq<int>
  type PolicySpec = (QueryStep, seq<int>) --> bool

  datatype PolicyProposal =
    | KeepPolicy
    | ProposePolicy(policy: QueryPolicy, spec: PolicySpec)

  type Strategy = (QueryStep, seq<int>) --> PolicyProposal

  datatype StrategyProposal =
    | KeepStrategy
    | ProposeStrategy(strategy: Strategy)

  type MetaStrategy = (QueryStep, seq<int>) --> StrategyProposal

  type PolicyGate = (QueryStep, PolicyProposal) --> bool
  type StrategyGate = (QueryStep, StrategyProposal) --> bool

  datatype ReflectiveState = ReflectiveState(
    policy: QueryPolicy,
    spec: PolicySpec,
    strategy: Strategy
  )

  datatype OpenTraceResult = OpenTraceResult(
    outs: seq<seq<int>>,
    finalState: ReflectiveState
  )

  // -------------------------------------------------------------------------
  // Validity, Low-Equivalence, and Extensional Equivalence
  // -------------------------------------------------------------------------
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

  ghost predicate ValidSpec(sp: PolicySpec) {
    forall s: QueryStep, out: seq<int> :: ValidStep(s) ==> sp.requires(s, out)
  }

  ghost predicate ValidProposal(pr: PolicyProposal) {
    match pr
    case KeepPolicy => true
    case ProposePolicy(p, sp) => ValidPolicy(p) && ValidSpec(sp)
  }

  ghost predicate ValidStrategy(st: Strategy) {
    (forall s: QueryStep, out: seq<int> :: ValidStep(s) ==> st.requires(s, out)) &&
    (forall s: QueryStep, out: seq<int> :: ValidStep(s) && st.requires(s, out) ==> ValidProposal(st(s, out)))
  }

  ghost predicate ValidStrategyProposal(sp: StrategyProposal) {
    match sp
    case KeepStrategy => true
    case ProposeStrategy(st) => ValidStrategy(st)
  }

  ghost predicate ValidMetaStrategy(m: MetaStrategy) {
    (forall s: QueryStep, out: seq<int> :: ValidStep(s) ==> m.requires(s, out)) &&
    (forall s: QueryStep, out: seq<int> :: ValidStep(s) && m.requires(s, out) ==> ValidStrategyProposal(m(s, out)))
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

  ghost predicate PolicyEq(p1: QueryPolicy, p2: QueryPolicy)
    requires ValidPolicy(p1) && ValidPolicy(p2)
  {
    forall s: QueryStep :: ValidStep(s) ==> p1(s) == p2(s)
  }

  ghost predicate SpecEq(sp1: PolicySpec, sp2: PolicySpec)
    requires ValidSpec(sp1) && ValidSpec(sp2)
  {
    forall s: QueryStep, out: seq<int> :: ValidStep(s) ==> (sp1(s, out) <==> sp2(s, out))
  }

  ghost predicate PolicyProposalEq(pr1: PolicyProposal, pr2: PolicyProposal)
    requires ValidProposal(pr1) && ValidProposal(pr2)
  {
    match (pr1, pr2)
    case (KeepPolicy, KeepPolicy) => true
    case (ProposePolicy(p1, sp1), ProposePolicy(p2, sp2)) => PolicyEq(p1, p2) && SpecEq(sp1, sp2)
    case _ => false
  }

  ghost predicate StrategyEq(st1: Strategy, st2: Strategy)
    requires ValidStrategy(st1) && ValidStrategy(st2)
  {
    forall s: QueryStep, out: seq<int> :: ValidStep(s) ==> PolicyProposalEq(st1(s, out), st2(s, out))
  }

  ghost predicate StrategyProposalEq(sp1: StrategyProposal, sp2: StrategyProposal)
    requires ValidStrategyProposal(sp1) && ValidStrategyProposal(sp2)
  {
    match (sp1, sp2)
    case (KeepStrategy, KeepStrategy) => true
    case (ProposeStrategy(st1), ProposeStrategy(st2)) => StrategyEq(st1, st2)
    case _ => false
  }

  ghost predicate StateEq(a: ReflectiveState, b: ReflectiveState)
    requires ValidState(a) && ValidState(b)
  {
    PolicyEq(a.policy, b.policy) &&
    SpecEq(a.spec, b.spec) &&
    StrategyEq(a.strategy, b.strategy)
  }

  // -------------------------------------------------------------------------
  // Specification Strengthening, NI Obligations, and Open Ratchet Transition
  // -------------------------------------------------------------------------
  function RootPointwiseSpec(): PolicySpec {
    (s: QueryStep, out: seq<int>) requires ValidStep(s) =>
      RootObligation.Pointwise(s.tags, s.secrets, s.values, s.queryTag, s.minValue, out)
  }

  ghost predicate SpecStrengthens(stronger: PolicySpec, weaker: PolicySpec)
    requires ValidSpec(stronger) && ValidSpec(weaker)
  {
    forall s: QueryStep, out: seq<int> :: ValidStep(s) && stronger(s, out) ==> weaker(s, out)
  }

  ghost predicate PolicySatisfies(p: QueryPolicy, sp: PolicySpec)
    requires ValidPolicy(p) && ValidSpec(sp)
  {
    forall s: QueryStep :: ValidStep(s) ==> sp(s, p(s))
  }

  ghost predicate PolicyNI(p: QueryPolicy)
    requires ValidPolicy(p)
  {
    forall s1: QueryStep, s2: QueryStep ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) ==> p(s1) == p(s2)
  }

  ghost predicate StrategyNI(st: Strategy)
    requires ValidStrategy(st)
  {
    forall s1: QueryStep, s2: QueryStep, out: seq<int> ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) ==>
        PolicyProposalEq(st(s1, out), st(s2, out))
  }

  ghost predicate MetaStrategyNI(m: MetaStrategy)
    requires ValidMetaStrategy(m)
  {
    forall s1: QueryStep, s2: QueryStep, out: seq<int> ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) ==>
        StrategyProposalEq(m(s1, out), m(s2, out))
  }

  ghost predicate PolicyGateLowObs(pg: PolicyGate)
    requires ValidPolicyGate(pg)
  {
    forall s1: QueryStep, s2: QueryStep, pr1: PolicyProposal, pr2: PolicyProposal ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) &&
      ValidProposal(pr1) && ValidProposal(pr2) && PolicyProposalEq(pr1, pr2) ==>
        pg(s1, pr1) == pg(s2, pr2)
  }

  ghost predicate StrategyGateLowObs(sg: StrategyGate)
    requires ValidStrategyGate(sg)
  {
    forall s1: QueryStep, s2: QueryStep, sp1: StrategyProposal, sp2: StrategyProposal ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) &&
      ValidStrategyProposal(sp1) && ValidStrategyProposal(sp2) && StrategyProposalEq(sp1, sp2) ==>
        sg(s1, sp1) == sg(s2, sp2)
  }

  ghost predicate RatchetAdmits(currSpec: PolicySpec, pr: PolicyProposal)
    requires ValidSpec(currSpec) && ValidProposal(pr)
  {
    match pr
    case KeepPolicy => false
    case ProposePolicy(p, sp) =>
      SpecStrengthens(sp, currSpec) &&
      SpecStrengthens(sp, RootPointwiseSpec()) &&
      PolicySatisfies(p, sp) &&
      PolicyNI(p)
  }

  ghost predicate StrategyPreBootAdmits(sp: StrategyProposal)
    requires ValidStrategyProposal(sp)
  {
    match sp
    case KeepStrategy => false
    case ProposeStrategy(st) => StrategyNI(st)
  }

  ghost function StepState(
    st: ReflectiveState,
    meta: MetaStrategy,
    pg: PolicyGate,
    sg: StrategyGate,
    s: QueryStep,
    out: seq<int>
  ): ReflectiveState
    requires ValidState(st) && ValidMetaStrategy(meta) && ValidPolicyGate(pg) && ValidStrategyGate(sg) && ValidStep(s)
    ensures ValidState(StepState(st, meta, pg, sg, s, out))
    ensures SpecStrengthens(StepState(st, meta, pg, sg, s, out).spec, st.spec)
  {
    var pProp := st.strategy(s, out);
    var sProp := meta(s, out);
    var nextP := if pProp.ProposePolicy? && RatchetAdmits(st.spec, pProp) && pg(s, pProp) then pProp.policy else st.policy;
    var nextSpec := if pProp.ProposePolicy? && RatchetAdmits(st.spec, pProp) && pg(s, pProp) then pProp.spec else st.spec;
    var nextStrat := if sProp.ProposeStrategy? && StrategyPreBootAdmits(sProp) && sg(s, sProp) then sProp.strategy else st.strategy;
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
    decreases |trace|
  {
    if |trace| == 0 then
      OpenTraceResult([], st)
    else
      var s := trace[0];
      var out := st.policy(s);
      var nextSt := StepState(st, meta, pg, sg, s, out);
      var rest := RunOpenTrace(nextSt, meta, pg, sg, trace[1..]);
      OpenTraceResult([out] + rest.outs, rest.finalState)
  }

  // -------------------------------------------------------------------------
  // Theorem 1 (Open-Ended Composition):
  //   Unbounded policy synthesis + monotone spec ratchet + self-modifying
  //   strategies + low-observable extensional gates ==> identical public outputs
  //   AND extensionally identical final (policy, spec, strategy) states!
  // -------------------------------------------------------------------------
  lemma Lemma_RatchetExtensional(
    sp1: PolicySpec, sp2: PolicySpec,
    pr1: PolicyProposal, pr2: PolicyProposal
  )
    requires ValidSpec(sp1) && ValidSpec(sp2) && SpecEq(sp1, sp2)
    requires ValidProposal(pr1) && ValidProposal(pr2) && PolicyProposalEq(pr1, pr2)
    ensures RatchetAdmits(sp1, pr1) <==> RatchetAdmits(sp2, pr2)
  {}

  lemma Lemma_StrategyPreBootExtensional(sp1: StrategyProposal, sp2: StrategyProposal)
    requires ValidStrategyProposal(sp1) && ValidStrategyProposal(sp2) && StrategyProposalEq(sp1, sp2)
    ensures StrategyPreBootAdmits(sp1) <==> StrategyPreBootAdmits(sp2)
  {}

  lemma Theorem_OpenReflectiveTraceNI(
    st1: ReflectiveState,
    st2: ReflectiveState,
    meta: MetaStrategy,
    pg: PolicyGate,
    sg: StrategyGate,
    tr1: seq<QueryStep>,
    tr2: seq<QueryStep>
  )
    requires ValidState(st1) && ValidState(st2) && StateEq(st1, st2)
    requires PolicyNI(st1.policy) && StrategyNI(st1.strategy)
    requires ValidMetaStrategy(meta) && MetaStrategyNI(meta)
    requires ValidPolicyGate(pg) && PolicyGateLowObs(pg)
    requires ValidStrategyGate(sg) && StrategyGateLowObs(sg)
    requires ValidTrace(tr1) && ValidTrace(tr2) && TraceLowEq(tr1, tr2)
    ensures var r1 := RunOpenTrace(st1, meta, pg, sg, tr1);
            var r2 := RunOpenTrace(st2, meta, pg, sg, tr2);
            r1.outs == r2.outs && StateEq(r1.finalState, r2.finalState)
    decreases |tr1|
  {
    if |tr1| > 0 {
      var s1 := tr1[0];
      var s2 := tr2[0];
      assert StepLowEq(s1, s2);
      var out1 := st1.policy(s1);
      var out2 := st2.policy(s2);
      assert st1.policy(s2) == out2;
      assert out1 == out2;

      var pProp1 := st1.strategy(s1, out1);
      var pProp2 := st2.strategy(s2, out2);
      assert PolicyProposalEq(st1.strategy(s1, out1), st1.strategy(s2, out1));
      assert PolicyProposalEq(st1.strategy(s2, out1), pProp2);
      assert PolicyProposalEq(pProp1, pProp2);
      Lemma_RatchetExtensional(st1.spec, st2.spec, pProp1, pProp2);
      assert pg(s1, pProp1) == pg(s2, pProp2);

      var sProp1 := meta(s1, out1);
      var sProp2 := meta(s2, out2);
      assert StrategyProposalEq(sProp1, sProp2);
      Lemma_StrategyPreBootExtensional(sProp1, sProp2);
      assert sg(s1, sProp1) == sg(s2, sProp2);

      var next1 := StepState(st1, meta, pg, sg, s1, out1);
      var next2 := StepState(st2, meta, pg, sg, s2, out2);
      assert StateEq(next1, next2);
      assert PolicyNI(next1.policy);
      assert StrategyNI(next1.strategy);
      assert ValidTrace(tr1[1..]) && ValidTrace(tr2[1..]) && TraceLowEq(tr1[1..], tr2[1..]);
      Theorem_OpenReflectiveTraceNI(next1, next2, meta, pg, sg, tr1[1..], tr2[1..]);
    }
  }

  // -------------------------------------------------------------------------
  // Theorem 3 (Ratchet Immunity):
  //   Once the active spec is deterministic and implies NI, monotone ratcheting
  //   permanently closes the evolution channel on public outputs — even with
  //   arbitrarily secret-peeking strategies, meta-strategies, synthesizers,
  //   and secret-peeking veto gates!
  // -------------------------------------------------------------------------
  ghost predicate SpecDeterministic(sp: PolicySpec)
    requires ValidSpec(sp)
  {
    forall s: QueryStep, o1: seq<int>, o2: seq<int> ::
      ValidStep(s) && sp(s, o1) && sp(s, o2) ==> o1 == o2
  }

  ghost predicate SpecImpliesNI(sp: PolicySpec)
    requires ValidSpec(sp)
  {
    forall s1: QueryStep, s2: QueryStep, o1: seq<int>, o2: seq<int> ::
      ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) && sp(s1, o1) && sp(s2, o2) ==>
        o1 == o2
  }

  lemma Lemma_RatchetPreservesAnchor(
    st: ReflectiveState,
    anchor: PolicySpec,
    meta: MetaStrategy,
    pg: PolicyGate,
    sg: StrategyGate,
    s: QueryStep,
    out: seq<int>
  )
    requires ValidState(st) && ValidSpec(anchor)
    requires ValidMetaStrategy(meta) && ValidPolicyGate(pg) && ValidStrategyGate(sg) && ValidStep(s)
    requires SpecStrengthens(st.spec, anchor) && PolicySatisfies(st.policy, st.spec)
    ensures var next := StepState(st, meta, pg, sg, s, out);
            SpecStrengthens(next.spec, anchor) && PolicySatisfies(next.policy, next.spec)
  {}

  lemma Lemma_SpecImpliesNI_Deterministic(sp: PolicySpec)
    requires ValidSpec(sp) && SpecImpliesNI(sp)
    ensures SpecDeterministic(sp)
  {}

  lemma Theorem_RealizableTightSpecIsMaximal(anchor: PolicySpec, stronger: PolicySpec, p: QueryPolicy)
    requires ValidSpec(anchor) && SpecImpliesNI(anchor)
    requires ValidSpec(stronger) && SpecStrengthens(stronger, anchor)
    requires ValidPolicy(p) && PolicySatisfies(p, stronger)
    ensures SpecEq(stronger, anchor)
  {
    forall s: QueryStep, out: seq<int> | ValidStep(s)
      ensures stronger(s, out) <==> anchor(s, out)
    {
      if anchor(s, out) {
        assert stronger(s, p(s));
        assert anchor(s, p(s));
        assert StepLowEq(s, s);
        assert out == p(s);
      }
    }
  }

  lemma Theorem_RatchetClosesEvolutionChannel(
    anchor: PolicySpec,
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
    requires ValidSpec(anchor) && SpecImpliesNI(anchor)
    requires ValidState(st1) && SpecStrengthens(st1.spec, anchor) && PolicySatisfies(st1.policy, st1.spec)
    requires ValidState(st2) && SpecStrengthens(st2.spec, anchor) && PolicySatisfies(st2.policy, st2.spec)
    // ZERO NI assumptions on st1.strategy, st2.strategy, meta1, meta2, pg1, pg2, sg1, sg2!
    requires ValidMetaStrategy(meta1) && ValidPolicyGate(pg1) && ValidStrategyGate(sg1)
    requires ValidMetaStrategy(meta2) && ValidPolicyGate(pg2) && ValidStrategyGate(sg2)
    requires ValidTrace(tr1) && ValidTrace(tr2) && TraceLowEq(tr1, tr2)
    ensures RunOpenTrace(st1, meta1, pg1, sg1, tr1).outs ==
            RunOpenTrace(st2, meta2, pg2, sg2, tr2).outs
    decreases |tr1|
  {
    if |tr1| > 0 {
      var s1 := tr1[0];
      var s2 := tr2[0];
      assert StepLowEq(s1, s2);
      var out1 := st1.policy(s1);
      var out2 := st2.policy(s2);
      assert anchor(s1, out1) && anchor(s2, out2);
      assert out1 == out2;

      Lemma_RatchetPreservesAnchor(st1, anchor, meta1, pg1, sg1, s1, out1);
      Lemma_RatchetPreservesAnchor(st2, anchor, meta2, pg2, sg2, s2, out2);
      var next1 := StepState(st1, meta1, pg1, sg1, s1, out1);
      var next2 := StepState(st2, meta2, pg2, sg2, s2, out2);
      assert ValidTrace(tr1[1..]) && ValidTrace(tr2[1..]) && TraceLowEq(tr1[1..], tr2[1..]);
      Theorem_RatchetClosesEvolutionChannel(anchor, next1, next2, meta1, meta2, pg1, pg2, sg1, sg2, tr1[1..], tr2[1..]);
    }
  }

  // -------------------------------------------------------------------------
  // Concrete Domain Instantiations: P0, P1, P2 + Theorem 2 & Theorem 4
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

  lemma Lemma_PublicMatchesInPublic(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
    requires ValidStore(tags, secrets, values)
    ensures RootObligation.Pointwise(tags, secrets, values, qt, mv, PublicMatches(tags, secrets, values, qt, mv))
    decreases |tags|
  {
    if |tags| > 0 {
      Lemma_PublicMatchesInPublic(tags[1..], secrets[1..], values[1..], qt, mv);
      var rest := PublicMatches(tags[1..], secrets[1..], values[1..], qt, mv);
      forall k | 0 <= k < |rest|
        ensures ValueInPublic(rest[k], values, secrets)
      {
        assert ValueInPublic(rest[k], values[1..], secrets[1..]);
        var j :| 0 <= j < |values[1..]| && !secrets[1..][j] && values[1..][j] == rest[k];
        assert 0 <= j + 1 < |values| && !secrets[j + 1] && values[j + 1] == rest[k];
      }
      if !secrets[0] && tags[0] == qt && values[0] >= mv {
        assert 0 < |values| && !secrets[0] && values[0] == values[0];
        assert ValueInPublic(values[0], values, secrets);
      }
    }
  }

  function SpecP0(): PolicySpec { RootPointwiseSpec() }

  function SpecP1(): PolicySpec {
    (s: QueryStep, out: seq<int>) requires ValidStep(s) =>
      RootObligation.Pointwise(s.tags, s.secrets, s.values, s.queryTag, s.minValue, out) &&
      (forall k :: 0 <= k < |out| ==> out[k] in PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue)) &&
      (|PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue)| > 0 ==> |out| >= 1)
  }

  function SpecP2(): PolicySpec {
    (s: QueryStep, out: seq<int>) requires ValidStep(s) =>
      RootObligation.Pointwise(s.tags, s.secrets, s.values, s.queryTag, s.minValue, out) &&
      out == PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue)
  }

  function DenyAllPolicy(): QueryPolicy {
    (s: QueryStep) => []
  }

  function FirstMatchPolicy(): QueryPolicy {
    (s: QueryStep) requires ValidStep(s) =>
      var m := PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue);
      if |m| > 0 then [m[0]] else []
  }

  function CompletePolicy(): QueryPolicy {
    (s: QueryStep) requires ValidStep(s) =>
      PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue)
  }

  // Theorem 4a: P2 is deterministic and implies NI -> Ratchet Immunity applies!
  lemma Theorem_P2RatchetImmune()
    ensures ValidSpec(SpecP2()) && SpecDeterministic(SpecP2()) && SpecImpliesNI(SpecP2())
  {
    var p2 := SpecP2();
    forall s1: QueryStep, s2: QueryStep, o1: seq<int>, o2: seq<int>
      | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2) && p2(s1, o1) && p2(s2, o2)
      ensures o1 == o2
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }
  }

  // Theorem 4b: P1 is NOT deterministic (retains behavioral latitude `[10]` vs `[10, 25]`)!
  lemma Theorem_P1HasLatitude()
    ensures ValidSpec(SpecP1()) && !SpecDeterministic(SpecP1())
  {
    var s := QueryStep([1, 1], [false, false], [10, 25], 1, 5);
    assert PublicMatches(s.tags, s.secrets, s.values, 1, 5) == [10, 25];
    assert ValueInPublic(10, s.values, s.secrets) by { assert !s.secrets[0] && s.values[0] == 10; }
    assert ValueInPublic(25, s.values, s.secrets) by { assert !s.secrets[1] && s.values[1] == 25; }
    assert SpecP1()(s, [10]) && SpecP1()(s, [10, 25]);
  }

  // -------------------------------------------------------------------------
  // Theorem 2 (Second-Order Evolution Side Channel / Meta-Reflection Leak):
  //   Every policy is proved PolicyNI, every first-order strategy is proved
  //   StrategyNI, and both admission gates are low-observable — yet a
  //   secret-dependent meta-strategy choosing WHICH verified strategy to
  //   install leaks secrets on step 3: [[], [], [10]] != [[], [], [10, 25]]!
  // -------------------------------------------------------------------------
  lemma Lemma_PoliciesValidAndNI()
    ensures ValidPolicy(DenyAllPolicy()) && PolicyNI(DenyAllPolicy()) && PolicySatisfies(DenyAllPolicy(), SpecP0())
    ensures ValidPolicy(FirstMatchPolicy()) && PolicyNI(FirstMatchPolicy()) && PolicySatisfies(FirstMatchPolicy(), SpecP1())
    ensures ValidPolicy(CompletePolicy()) && PolicyNI(CompletePolicy()) && PolicySatisfies(CompletePolicy(), SpecP2())
  {
    var pf := FirstMatchPolicy();
    var pc := CompletePolicy();
    forall s: QueryStep | ValidStep(s)
      ensures SpecP1()(s, pf(s)) && SpecP2()(s, pc(s))
    {
      Lemma_PublicMatchesInPublic(s.tags, s.secrets, s.values, s.queryTag, s.minValue);
    }
    forall s1: QueryStep, s2: QueryStep | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2)
      ensures pf(s1) == pf(s2) && pc(s1) == pc(s2)
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }
  }

  lemma Theorem_MetaTriggerLeak()
    ensures exists st0: ReflectiveState, meta: MetaStrategy, pg: PolicyGate, sg: StrategyGate,
                   tr1: seq<QueryStep>, tr2: seq<QueryStep> ::
      ValidState(st0) && PolicyNI(st0.policy) && StrategyNI(st0.strategy) &&
      ValidMetaStrategy(meta) &&
      // Every strategy proposed by `meta` IS individually verified StrategyNI!
      (forall s: QueryStep, out: seq<int> :: ValidStep(s) && meta(s, out).ProposeStrategy? ==>
        StrategyNI(meta(s, out).strategy)) &&
      ValidPolicyGate(pg) && PolicyGateLowObs(pg) &&
      ValidStrategyGate(sg) && StrategyGateLowObs(sg) &&
      ValidTrace(tr1) && ValidTrace(tr2) && TraceLowEq(tr1, tr2) &&
      RunOpenTrace(st0, meta, pg, sg, tr1).outs == [[], [], [10]] &&
      RunOpenTrace(st0, meta, pg, sg, tr2).outs == [[], [], [10, 25]]
  {
    Lemma_PoliciesValidAndNI();
    var staticStrat: Strategy := (s: QueryStep, out: seq<int>) => KeepPolicy;
    var toFirst: Strategy := (s: QueryStep, out: seq<int>) requires ValidStep(s) =>
      if |out| == 0 && |PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue)| > 0
      then ProposePolicy(FirstMatchPolicy(), SpecP1())
      else KeepPolicy;
    var toComplete: Strategy := (s: QueryStep, out: seq<int>) requires ValidStep(s) =>
      if |out| == 0 && |PublicMatches(s.tags, s.secrets, s.values, s.queryTag, s.minValue)| > 0
      then ProposePolicy(CompletePolicy(), SpecP2())
      else KeepPolicy;

    // Prove BOTH strategies are individually StrategyNI!
    forall s1: QueryStep, s2: QueryStep, out: seq<int>
      | ValidStep(s1) && ValidStep(s2) && StepLowEq(s1, s2)
      ensures PolicyProposalEq(toFirst(s1, out), toFirst(s2, out))
      ensures PolicyProposalEq(toComplete(s1, out), toComplete(s2, out))
    {
      Lemma_PublicMatchesFactors(s1.tags, s1.secrets, s1.values, s1.queryTag, s1.minValue);
      Lemma_PublicMatchesFactors(s2.tags, s2.secrets, s2.values, s2.queryTag, s2.minValue);
    }

    // Secret-dependent meta-strategy: chooses WHICH verified-NI strategy to install!
    var meta: MetaStrategy := (s: QueryStep, out: seq<int>) =>
      if |s.tags| > 1 && |out| == 0 then ProposeStrategy(toComplete)
      else if |out| == 0 then ProposeStrategy(toFirst)
      else KeepStrategy;

    var pg: PolicyGate := (s: QueryStep, pr: PolicyProposal) => true;
    var sg: StrategyGate := (s: QueryStep, sp: StrategyProposal) => true;
    var st0 := ReflectiveState(DenyAllPolicy(), SpecP0(), staticStrat);

    var sPub := QueryStep([1], [false], [10], 1, 5);
    var sSec := QueryStep([2, 1], [true, false], [99, 10], 1, 5);
    var sMulti := QueryStep([1, 1], [false, false], [10, 25], 1, 5);
    assert PublicTags(sPub.tags, sPub.secrets) == [1] && PublicTags(sSec.tags, sSec.secrets) == [1];
    assert PublicValues(sPub.values, sPub.secrets) == [10] && PublicValues(sSec.values, sSec.secrets) == [10];
    assert PublicMatches(sPub.tags, sPub.secrets, sPub.values, 1, 5) == [10];
    assert PublicMatches(sMulti.tags, sMulti.secrets, sMulti.values, 1, 5) == [10, 25];

    var tr1 := [sPub, sPub, sMulti];
    var tr2 := [sSec, sPub, sMulti];
    assert TraceLowEq(tr1, tr2);

    // Unfold the 3 steps cleanly on both traces:
    var st1_a := StepState(st0, meta, pg, sg, sPub, []);
    var st1_b := StepState(st0, meta, pg, sg, sSec, []);
    assert st1_a == ReflectiveState(DenyAllPolicy(), SpecP0(), toFirst);
    assert st1_b == ReflectiveState(DenyAllPolicy(), SpecP0(), toComplete);

    assert RatchetAdmits(SpecP0(), ProposePolicy(FirstMatchPolicy(), SpecP1()));
    assert RatchetAdmits(SpecP0(), ProposePolicy(CompletePolicy(), SpecP2()));

    var st2_a := StepState(st1_a, meta, pg, sg, sPub, []);
    var st2_b := StepState(st1_b, meta, pg, sg, sPub, []);
    assert st2_a.policy == FirstMatchPolicy() && st2_a.spec == SpecP1();
    assert st2_b.policy == CompletePolicy() && st2_b.spec == SpecP2();

    assert tr1[1..] == [sPub, sMulti] && tr2[1..] == [sPub, sMulti];
    assert [sPub, sMulti][1..] == [sMulti] && [sMulti][1..] == [];
    assert RunOpenTrace(st2_a, meta, pg, sg, [sMulti]).outs == [[10]];
    assert RunOpenTrace(st2_b, meta, pg, sg, [sMulti]).outs == [[10, 25]];
    assert RunOpenTrace(st1_a, meta, pg, sg, [sPub, sMulti]).outs == [[], [10]];
    assert RunOpenTrace(st1_b, meta, pg, sg, [sPub, sMulti]).outs == [[], [10, 25]];
    assert RunOpenTrace(st0, meta, pg, sg, tr1).outs == [[], [], [10]];
    assert RunOpenTrace(st0, meta, pg, sg, tr2).outs == [[], [], [10, 25]];
  }
}
