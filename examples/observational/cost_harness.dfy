include "root.dfy"
include "prev_spec.dfy"
include "next_spec.dfy"
include "candidate.dfy"

// =========================================================================
// Immutable Host Ratchet Harness for `proto:cost-query-policy`
//
// Enforces monotone strengthening along BOTH pointwise (value/cost) AND
// relational (observation model: `Obs_Value` -> `Obs_Cost`) axes for bounded
// stores (`|tags| <= 8`), plus constructive realizability of `queryCost`.
// =========================================================================

lemma HostCheck_StrengthensPrev_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>,
  queryTag: int, minValue: int, out: seq<int>, cost: int
)
  requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  requires NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, out, cost)
  ensures PrevSpec.Pointwise(tags, secrets, values, queryTag, minValue, out, cost)
{}

lemma HostCheck_StrengthensPrev_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, out1: seq<int>, cost1: int, out2: seq<int>, cost2: int
)
  requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
  requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  requires NextSpec.Pointwise(t1, s1, v1, queryTag, minValue, out1, cost1)
  requires NextSpec.Pointwise(t2, s2, v2, queryTag, minValue, out2, cost2)
  requires NextSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, cost1, out2, cost2)
  ensures PrevSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, cost1, out2, cost2)
{}

lemma HostCheck_StrengthensRoot_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>,
  queryTag: int, minValue: int, out: seq<int>, cost: int
)
  requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  requires NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, out, cost)
  ensures RootObligation.Pointwise(tags, secrets, values, queryTag, minValue, out) && cost >= 0
{}

lemma HostCheck_StrengthensRoot_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, out1: seq<int>, cost1: int, out2: seq<int>, cost2: int
)
  requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
  requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  requires NextSpec.Pointwise(t1, s1, v1, queryTag, minValue, out1, cost1)
  requires NextSpec.Pointwise(t2, s2, v2, queryTag, minValue, out2, cost2)
  requires NextSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, cost1, out2, cost2)
  ensures RootObligation.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, out2)
{}

lemma HostCheck_ImplSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>,
  queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  ensures var r := queryCost(QueryInput(tags, secrets, values, queryTag, minValue));
          NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, r.out, r.cost)
{
  ProveSatisfiesNext_Pointwise(tags, secrets, values, queryTag, minValue);
}

lemma HostCheck_ImplSatisfiesNext_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
  requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  ensures var r1 := queryCost(QueryInput(t1, s1, v1, queryTag, minValue));
          var r2 := queryCost(QueryInput(t2, s2, v2, queryTag, minValue));
          NextSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, r1.out, r1.cost, r2.out, r2.cost)
{
  ProveSatisfiesNext_Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue);
}
