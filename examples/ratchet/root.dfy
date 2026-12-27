// =========================================================================
// Immutable Root Obligations (P0) for Self-Strengthening `proto:allocator`
//
// Every generation — including Gen 0 and any generation after host rollback
// — MUST satisfy `RootObligation`. A reflective agent may ratchet its active
// specification strictly stronger (`P0 <- P1 <- P2 <- ...`), but can NEVER
// weaken `RootObligation` or its currently active specification via `evolve`.
// =========================================================================

module RootObligation {
  function Sum(xs: seq<int>): int
    decreases |xs|
  {
    if |xs| == 0 then 0 else xs[0] + Sum(xs[1..])
  }

  predicate ValidRequests(requests: seq<int>)
  {
    forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  }

  // Root Pointwise Obligation: Boundedness + Budget Conservation
  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  {
    |alloc| == |requests| &&
    (forall i :: 0 <= i < |requests| ==> 0 <= alloc[i] <= requests[i]) &&
    Sum(alloc) <= budget
  }

  // Root 2-Safety Relational Obligation: Resource Monotonicity
  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>)
  {
    |a1| == |requests| &&
    |a2| == |requests| &&
    (forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i])
  }
}
