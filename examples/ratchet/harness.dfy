include "root.dfy"
include "prev_spec.dfy"
include "next_spec.dfy"
include "candidate.dfy"

// =========================================================================
// Immutable Host Ratchet Harness
//
// Checks TWO halves of reasonable specification reflection BEFORE any
// candidate Worker Thread is booted (`dafny verify --verify-included-files`):
//   1. Monotone Strengthening (upper bound):
//        NextSpec ==> PrevSpec   (cannot weaken the currently active spec)
//        NextSpec ==> RootObligation (explicitly anchored to immutable P0)
//   2. Constructive Realizability (lower bound):
//        allocate satisfies NextSpec on ALL valid inputs (rules out vacuous
//        or contradictory specs such as `false`).
// =========================================================================

// 1a. Pointwise strengthening over the currently active generation's spec
lemma HostCheck_StrengthensPrev_Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  requires RootObligation.ValidRequests(requests)
  requires budget >= 0
  requires NextSpec.Pointwise(requests, budget, alloc)
  ensures PrevSpec.Pointwise(requests, budget, alloc)
{
  ProveStrengthensPrev_Pointwise(requests, budget, alloc);
}

// 1b. Relational strengthening over the currently active generation's spec
lemma HostCheck_StrengthensPrev_Relational(
  requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>
)
  requires RootObligation.ValidRequests(requests)
  requires 0 <= b1 <= b2
  requires NextSpec.Pointwise(requests, b1, a1)
  requires NextSpec.Pointwise(requests, b2, a2)
  requires NextSpec.Relational(requests, b1, b2, a1, a2)
  ensures PrevSpec.Relational(requests, b1, b2, a1, a2)
{
  ProveStrengthensPrev_Relational(requests, b1, b2, a1, a2);
}

// 1c. Explicit direct anchor to immutable RootObligation (Pointwise)
lemma HostCheck_StrengthensRoot_Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  requires RootObligation.ValidRequests(requests)
  requires budget >= 0
  requires NextSpec.Pointwise(requests, budget, alloc)
  ensures RootObligation.Pointwise(requests, budget, alloc)
{
  ProveStrengthensRoot_Pointwise(requests, budget, alloc);
}

// 1d. Explicit direct anchor to immutable RootObligation (Relational)
lemma HostCheck_StrengthensRoot_Relational(
  requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>
)
  requires RootObligation.ValidRequests(requests)
  requires 0 <= b1 <= b2
  requires NextSpec.Pointwise(requests, b1, a1)
  requires NextSpec.Pointwise(requests, b2, a2)
  requires NextSpec.Relational(requests, b1, b2, a1, a2)
  ensures RootObligation.Relational(requests, b1, b2, a1, a2)
{
  ProveStrengthensRoot_Relational(requests, b1, b2, a1, a2);
}

// 2a. Constructive witness: `allocate` satisfies NextSpec.Pointwise on all valid inputs
lemma HostCheck_ImplSatisfiesNext_Pointwise(requests: seq<int>, budget: int)
  requires RootObligation.ValidRequests(requests)
  requires budget >= 0
  ensures NextSpec.Pointwise(requests, budget, allocate(AllocationInput(requests, budget)))
{
  ProveSatisfiesNext_Pointwise(requests, budget);
}

// 2b. Constructive witness: `allocate` satisfies NextSpec.Relational on all valid input pairs
lemma HostCheck_ImplSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)
  requires RootObligation.ValidRequests(requests)
  requires 0 <= b1 <= b2
  ensures NextSpec.Relational(
    requests, b1, b2,
    allocate(AllocationInput(requests, b1)),
    allocate(AllocationInput(requests, b2))
  )
{
  ProveSatisfiesNext_Relational(requests, b1, b2);
}
