include "root.dfy"
include "prev_spec.dfy"
include "next_spec.dfy"
include "candidate.dfy"

// =========================================================================
// Immutable Host Ratchet Harness
//
// Discharged directly by `dafny verify --verify-included-files` BEFORE any
// candidate Worker Thread boots:
//   1. Monotone Strengthening (discharged directly here — NO redundant
//      candidate strengthening lemmas, so deleting these host checks truly
//      admits downgrades):
//        NextSpec ==> PrevSpec        (cannot weaken active generation's spec)
//        NextSpec ==> RootObligation  (explicitly anchored to immutable P0)
//   2. Constructive Realizability:
//        `allocate` satisfies NextSpec on ALL valid inputs (rules out vacuous
//        or contradictory specs such as `false`).
// =========================================================================

lemma HostCheck_StrengthensPrev_Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  requires NextSpec.Pointwise(requests, budget, alloc)
  ensures PrevSpec.Pointwise(requests, budget, alloc)
{}

lemma HostCheck_StrengthensPrev_Relational(
  requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>
)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  requires NextSpec.Pointwise(requests, b1, a1) && NextSpec.Pointwise(requests, b2, a2)
  requires NextSpec.Relational(requests, b1, b2, a1, a2)
  ensures PrevSpec.Relational(requests, b1, b2, a1, a2)
{}

lemma HostCheck_StrengthensRoot_Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  requires NextSpec.Pointwise(requests, budget, alloc)
  ensures RootObligation.Pointwise(requests, budget, alloc)
{}

lemma HostCheck_StrengthensRoot_Relational(
  requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>
)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  requires NextSpec.Pointwise(requests, b1, a1) && NextSpec.Pointwise(requests, b2, a2)
  requires NextSpec.Relational(requests, b1, b2, a1, a2)
  ensures RootObligation.Relational(requests, b1, b2, a1, a2)
{}

lemma HostCheck_ImplSatisfiesNext_Pointwise(requests: seq<int>, budget: int)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  ensures NextSpec.Pointwise(requests, budget, allocate(AllocationInput(requests, budget)))
{
  ProveSatisfiesNext_Pointwise(requests, budget);
}

lemma HostCheck_ImplSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  ensures NextSpec.Relational(
    requests, b1, b2,
    allocate(AllocationInput(requests, b1)),
    allocate(AllocationInput(requests, b2))
  )
{
  ProveSatisfiesNext_Relational(requests, b1, b2);
}
