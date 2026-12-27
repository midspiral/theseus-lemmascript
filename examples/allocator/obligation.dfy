include "candidate.dfy"

// =========================================================================
// Immutable Host-Owned Obligations for `proto:allocator`
//
// The reflective agent may replace `allocate` and its proof, but CANNOT edit
// or weaken this file. `preBootGate` runs `lsc gen-check --backend=dafny`
// and `dafny verify --verify-included-files obligation.dfy` BEFORE any
// candidate Worker Thread is spawned.
// =========================================================================

function HostSum(xs: seq<int>): int
  decreases |xs|
{
  if |xs| == 0 then 0 else xs[0] + HostSum(xs[1..])
}

predicate HostValidRequests(requests: seq<int>)
{
  forall i :: 0 <= i < |requests| ==> requests[i] >= 0
}

// Obligation 1 (Boundedness): output length matches requests and 0 <= alloc[i] <= requests[i].
lemma HostObligation_Bounded(requests: seq<int>, budget: int)
  requires HostValidRequests(requests)
  requires budget >= 0
  ensures var alloc := allocate(AllocationInput(requests, budget));
          |alloc| == |requests| &&
          forall i :: 0 <= i < |requests| ==> 0 <= alloc[i] <= requests[i]
{
  ProveBounded(requests, budget);
}

// Obligation 2 (Budget Conservation): total allocation never exceeds available budget.
lemma HostObligation_BudgetCap(requests: seq<int>, budget: int)
  requires HostValidRequests(requests)
  requires budget >= 0
  ensures HostSum(allocate(AllocationInput(requests, budget))) <= budget
{
  ProveBudgetCap(requests, budget);
}

// Obligation 3 (Resource Monotonicity — 2-safety hyperproperty):
// Increasing budget can NEVER decrease any individual allocation for fixed requests.
lemma HostObligation_Monotonic(requests: seq<int>, budget1: int, budget2: int)
  requires HostValidRequests(requests)
  requires 0 <= budget1 <= budget2
  ensures var a1 := allocate(AllocationInput(requests, budget1));
          var a2 := allocate(AllocationInput(requests, budget2));
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
{
  ProveBounded(requests, budget1);
  ProveBounded(requests, budget2);
  ProveMonotonic(requests, budget1, budget2);
}
