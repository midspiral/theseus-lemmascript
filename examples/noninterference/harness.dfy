include "root.dfy"
include "prev_spec.dfy"
include "next_spec.dfy"
include "candidate.dfy"

// =========================================================================
// Immutable Host Ratchet Harness for `proto:query-policy`
//
// Discharged directly by `dafny verify --verify-included-files` BEFORE any
// candidate Worker Thread boots:
//   1. Monotone Strengthening (discharged directly here — zero redundant
//      candidate strengthening lemmas):
//        NextSpec ==> PrevSpec        (cannot weaken active generation's spec)
//        NextSpec ==> RootObligation  (permanently anchored to Non-Interference)
//   2. Constructive Realizability:
//        `query` satisfies NextSpec on ALL valid inputs & low-equivalent pairs.
// =========================================================================

lemma HostCheck_StrengthensPrev_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>,
  queryTag: int, minValue: int, out: seq<int>
)
  requires RootObligation.ValidStore(tags, secrets, values)
  requires NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, out)
  ensures PrevSpec.Pointwise(tags, secrets, values, queryTag, minValue, out)
{}

lemma HostCheck_StrengthensPrev_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, out1: seq<int>, out2: seq<int>
)
  requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  requires NextSpec.Pointwise(t1, s1, v1, queryTag, minValue, out1)
  requires NextSpec.Pointwise(t2, s2, v2, queryTag, minValue, out2)
  requires NextSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, out2)
  ensures PrevSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, out2)
{}

lemma HostCheck_StrengthensRoot_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>,
  queryTag: int, minValue: int, out: seq<int>
)
  requires RootObligation.ValidStore(tags, secrets, values)
  requires NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, out)
  ensures RootObligation.Pointwise(tags, secrets, values, queryTag, minValue, out)
{}

lemma HostCheck_StrengthensRoot_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, out1: seq<int>, out2: seq<int>
)
  requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  requires NextSpec.Pointwise(t1, s1, v1, queryTag, minValue, out1)
  requires NextSpec.Pointwise(t2, s2, v2, queryTag, minValue, out2)
  requires NextSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, out2)
  ensures RootObligation.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, out2)
{}

lemma HostCheck_ImplSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>,
  queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures NextSpec.Pointwise(
    tags, secrets, values, queryTag, minValue,
    query(QueryInput(tags, secrets, values, queryTag, minValue))
  )
{
  ProveSatisfiesNext_Pointwise(tags, secrets, values, queryTag, minValue);
}

lemma HostCheck_ImplSatisfiesNext_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  ensures NextSpec.Relational(
    t1, s1, v1, t2, s2, v2, queryTag, minValue,
    query(QueryInput(t1, s1, v1, queryTag, minValue)),
    query(QueryInput(t2, s2, v2, queryTag, minValue))
  )
{
  ProveSatisfiesNext_Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue);
}
