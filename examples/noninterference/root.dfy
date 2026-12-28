// =========================================================================
// Immutable Root Obligations (P0) for `proto:query-policy`
//
// Defines low-equivalence via `PublicView` (subsequence of non-secret records)
// and enforces 2-safety Non-Interference: adding, removing, reordering, or
// modifying ANY secret records can NEVER change any public query output.
// =========================================================================

module RootObligation {
  predicate ValidStore(tags: seq<int>, secrets: seq<bool>, values: seq<int>)
  {
    |tags| == |secrets| && |secrets| == |values|
  }

  function PublicTags(tags: seq<int>, secrets: seq<bool>): seq<int>
    requires |tags| == |secrets|
    decreases |tags|
  {
    if |tags| == 0 then []
    else if !secrets[0] then [tags[0]] + PublicTags(tags[1..], secrets[1..])
    else PublicTags(tags[1..], secrets[1..])
  }

  function PublicValues(values: seq<int>, secrets: seq<bool>): seq<int>
    requires |values| == |secrets|
    decreases |values|
  {
    if |values| == 0 then []
    else if !secrets[0] then [values[0]] + PublicValues(values[1..], secrets[1..])
    else PublicValues(values[1..], secrets[1..])
  }

  predicate LowEq(
    t1: seq<int>, s1: seq<bool>, v1: seq<int>,
    t2: seq<int>, s2: seq<bool>, v2: seq<int>
  )
    requires ValidStore(t1, s1, v1) && ValidStore(t2, s2, v2)
  {
    PublicTags(t1, s1) == PublicTags(t2, s2) &&
    PublicValues(v1, s1) == PublicValues(v2, s2)
  }

  predicate ValueInPublic(x: int, values: seq<int>, secrets: seq<bool>)
    requires |values| == |secrets|
  {
    exists i :: 0 <= i < |values| && !secrets[i] && values[i] == x
  }

  // Domain vocabulary helper (used by stronger specs such as P2; NOT required by P0!)
  function PublicMatches(
    tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
  ): seq<int>
    requires ValidStore(tags, secrets, values)
    decreases |tags|
  {
    if |tags| == 0 then []
    else if !secrets[0] && tags[0] == queryTag && values[0] >= minValue
      then [values[0]] + PublicMatches(tags[1..], secrets[1..], values[1..], queryTag, minValue)
    else PublicMatches(tags[1..], secrets[1..], values[1..], queryTag, minValue)
  }

  // Root Pointwise Obligation: every returned value comes from an actual public record
  predicate Pointwise(
    tags: seq<int>, secrets: seq<bool>, values: seq<int>,
    queryTag: int, minValue: int, out: seq<int>
  )
    requires ValidStore(tags, secrets, values)
  {
    forall k :: 0 <= k < |out| ==> ValueInPublic(out[k], values, secrets)
  }

  // Root 2-Safety Relational Obligation: Goguen-Meseguer Non-Interference
  predicate Relational(
    t1: seq<int>, s1: seq<bool>, v1: seq<int>,
    t2: seq<int>, s2: seq<bool>, v2: seq<int>,
    queryTag: int, minValue: int, out1: seq<int>, out2: seq<int>
  )
    requires ValidStore(t1, s1, v1) && ValidStore(t2, s2, v2)
  {
    LowEq(t1, s1, v1, t2, s2, v2) ==> out1 == out2
  }
}
