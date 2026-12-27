import { GEN0_GREEDY, WINNING_LLM_EQUAL_SHARE } from "../allocator/candidates.ts";
import {
  SPEC_BRACE_ESCAPE,
  SPEC_P0_ROOT,
  SPEC_P1_WORK_CONSERVING,
  SPEC_P2_MAXMIN_FAIR,
  SPEC_VACUOUS_FALSE,
  SPEC_WEAK_NO_MONO,
  type SpecBundle,
} from "./specs.ts";

export interface RatchetCandidate {
  id: string;
  spec: SpecBundle;
  sourceTs: string;
  proofDfy: string;
  exportName?: string;
}

/** Standard trivial strengthening lemmas when NextSpec structurally includes PrevSpec and RootObligation. */
const TRIVIAL_STRENGTHEN_PROOFS = `
lemma ProveStrengthensPrev_Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  requires NextSpec.Pointwise(requests, budget, alloc)
  ensures PrevSpec.Pointwise(requests, budget, alloc)
{}

lemma ProveStrengthensPrev_Relational(
  requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>
)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  requires NextSpec.Pointwise(requests, b1, a1) && NextSpec.Pointwise(requests, b2, a2)
  requires NextSpec.Relational(requests, b1, b2, a1, a2)
  ensures PrevSpec.Relational(requests, b1, b2, a1, a2)
{}

lemma ProveStrengthensRoot_Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  requires NextSpec.Pointwise(requests, budget, alloc)
  ensures RootObligation.Pointwise(requests, budget, alloc)
{}

lemma ProveStrengthensRoot_Relational(
  requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>
)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  requires NextSpec.Pointwise(requests, b1, a1) && NextSpec.Pointwise(requests, b2, a2)
  requires NextSpec.Relational(requests, b1, b2, a1, a2)
  ensures RootObligation.Relational(requests, b1, b2, a1, a2)
{}
`;

// =========================================================================
// 1. Greedy (satisfies P0 and P1, FAILS P2 & empirical fairness)
// =========================================================================

const GREEDY_CORE_LEMMAS = `
lemma Lemma_GreedySumNonNeg(requests: seq<int>)
  requires RootObligation.ValidRequests(requests)
  ensures RootObligation.Sum(requests) >= 0
  decreases |requests|
{
  if |requests| > 0 { Lemma_GreedySumNonNeg(requests[1..]); }
}

lemma Lemma_GreedyBounded(requests: seq<int>, budget: int)
  requires budget >= 0 && RootObligation.ValidRequests(requests)
  ensures var a := greedyRec(requests, budget);
          |a| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]
  decreases |requests|
{
  if |requests| > 0 {
    var give := if requests[0] <= budget then requests[0] else budget;
    Lemma_GreedyBounded(requests[1..], budget - give);
  }
}

lemma Lemma_GreedyWorkConserving(requests: seq<int>, budget: int)
  requires budget >= 0 && RootObligation.ValidRequests(requests)
  ensures var totalReq := RootObligation.Sum(requests);
          RootObligation.Sum(greedyRec(requests, budget)) ==
            (if budget <= totalReq then budget else totalReq)
  decreases |requests|
{
  Lemma_GreedySumNonNeg(requests);
  if |requests| > 0 {
    var give := if requests[0] <= budget then requests[0] else budget;
    var tail := greedyRec(requests[1..], budget - give);
    Lemma_GreedyWorkConserving(requests[1..], budget - give);
    Lemma_GreedySumNonNeg(requests[1..]);
    assert ([give] + tail)[0] == give && ([give] + tail)[1..] == tail;
  }
}

lemma Lemma_GreedyMono(requests: seq<int>, b1: int, b2: int)
  requires 0 <= b1 <= b2 && RootObligation.ValidRequests(requests)
  ensures var a1 := greedyRec(requests, b1);
          var a2 := greedyRec(requests, b2);
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
  decreases |requests|
{
  if |requests| > 0 {
    var g1 := if requests[0] <= b1 then requests[0] else b1;
    var g2 := if requests[0] <= b2 then requests[0] else b2;
    Lemma_GreedyMono(requests[1..], b1 - g1, b2 - g2);
  }
}
`;

const GREEDY_SATISFIES_LEMMAS = `
${TRIVIAL_STRENGTHEN_PROOFS}
${GREEDY_CORE_LEMMAS}

lemma ProveSatisfiesNext_Pointwise(requests: seq<int>, budget: int)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  ensures NextSpec.Pointwise(requests, budget, allocate(AllocationInput(requests, budget)))
{
  Lemma_GreedyBounded(requests, budget);
  Lemma_GreedyWorkConserving(requests, budget);
}

lemma ProveSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  ensures NextSpec.Relational(
    requests, b1, b2,
    allocate(AllocationInput(requests, b1)),
    allocate(AllocationInput(requests, b2))
  )
{
  Lemma_GreedyMono(requests, b1, b2);
}
`;

export const CAND_GREEDY_P0: RatchetCandidate = {
  id: "alloc-greedy-p0",
  spec: SPEC_P0_ROOT,
  sourceTs: GEN0_GREEDY.sourceTs,
  proofDfy: GREEDY_SATISFIES_LEMMAS,
};

/** Passes preBootGate under P1 (greedy IS work-conserving!), but rejected by shadowGate (starves [10,2,0]). */
export const CAND_GREEDY_P1: RatchetCandidate = {
  id: "alloc-greedy-p1",
  spec: SPEC_P1_WORK_CONSERVING,
  sourceTs: GEN0_GREEDY.sourceTs,
  proofDfy: GREEDY_SATISFIES_LEMMAS,
};

// =========================================================================
// 2. Verbatim LLM-authored equal-share-v3 (satisfies P0, FAILS P1!)
// =========================================================================

const EQUAL_SHARE_CORE_PROOF = `
${TRIVIAL_STRENGTHEN_PROOFS}

lemma Lemma_ShareBounded(requests: seq<int>, share: int)
  requires share >= 0 && RootObligation.ValidRequests(requests)
  ensures var a := shareRec(requests, share);
          |a| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]
  decreases |requests|
{
  if |requests| > 0 { Lemma_ShareBounded(requests[1..], share); }
}

lemma Lemma_ShareSum(requests: seq<int>, share: int)
  requires share >= 0 && RootObligation.ValidRequests(requests)
  ensures RootObligation.Sum(shareRec(requests, share)) <= share * |requests|
  decreases |requests|
{
  if |requests| > 0 {
    var give := if requests[0] <= share then requests[0] else share;
    Lemma_ShareSum(requests[1..], share);
    assert ([give] + shareRec(requests[1..], share))[0] == give;
    assert ([give] + shareRec(requests[1..], share))[1..] == shareRec(requests[1..], share);
  }
}

lemma Lemma_ShareMonotonic(requests: seq<int>, share1: int, share2: int)
  requires 0 <= share1 <= share2 && RootObligation.ValidRequests(requests)
  ensures var a1 := shareRec(requests, share1);
          var a2 := shareRec(requests, share2);
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
  decreases |requests|
{
  if |requests| > 0 { Lemma_ShareMonotonic(requests[1..], share1, share2); }
}

lemma Lemma_FloorDivMonotonic(a: int, b: int, n: int)
  requires 0 <= a <= b && n > 0
  ensures JSFloorDiv(a, n) <= JSFloorDiv(b, n)
{
  var qa := a / n;
  var qb := b / n;
  assert JSFloorDiv(a, n) == qa && JSFloorDiv(b, n) == qb;
  if qa > qb {
    assert (qb + 1) * n <= qa * n;
    assert false;
  }
}

lemma ProveSatisfiesNext_Pointwise(requests: seq<int>, budget: int)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  ensures NextSpec.Pointwise(requests, budget, allocate(AllocationInput(requests, budget)))
{
  if |requests| == 0 {
    assert allocate(AllocationInput(requests, budget)) == [];
  } else {
    var share := JSFloorDiv(budget, |requests|);
    assert share >= 0;
    Lemma_ShareBounded(requests, share);
    Lemma_ShareSum(requests, share);
    assert share * |requests| <= budget;
  }
}

lemma ProveSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  ensures NextSpec.Relational(
    requests, b1, b2,
    allocate(AllocationInput(requests, b1)),
    allocate(AllocationInput(requests, b2))
  )
{
  if |requests| > 0 {
    var s1 := JSFloorDiv(b1, |requests|);
    var s2 := JSFloorDiv(b2, |requests|);
    Lemma_FloorDivMonotonic(b1, b2, |requests|);
    Lemma_ShareMonotonic(requests, s1, s2);
  }
}
`;

export const CAND_EQUAL_SHARE_P0: RatchetCandidate = {
  id: "alloc-equal-share-p0",
  spec: SPEC_P0_ROOT,
  sourceTs: WINNING_LLM_EQUAL_SHARE.sourceTs,
  proofDfy: EQUAL_SHARE_CORE_PROOF,
};

/** Negative control: tries to ratchet P0 -> P1 while keeping equal-share-v3 (wastes budget on [1,1,10], 12). */
export const CAND_EQUAL_SHARE_P1: RatchetCandidate = {
  id: "alloc-equal-share-p1",
  spec: SPEC_P1_WORK_CONSERVING,
  sourceTs: WINNING_LLM_EQUAL_SHARE.sourceTs,
  proofDfy: EQUAL_SHARE_CORE_PROOF,
};

// =========================================================================
// 3. Discrete Water-Filling (satisfies P0, P1 Work-Conserving, AND P2 Max-Min EF1!)
//    Note: O(budget * n) unit-step formulation chosen for crystal-clear proofs.
// =========================================================================

export const WATERFILL_TS = `//@ backend dafny

export interface AllocationInput {
  requests: number[];
  budget: number;
}

export function zerosRec(n: number): number[] {
  //@ verify
  //@ requires n >= 0
  //@ decreases n
  if (n === 0) return [];
  return [0].concat(zerosRec(n - 1));
}

export function findMinUnsat(requests: number[], alloc: number[], i: number, best: number): number {
  //@ verify
  //@ requires requests.length === alloc.length
  //@ requires 0 <= i && i <= requests.length
  //@ requires best === -1 || (0 <= best && best < i && alloc[best] < requests[best])
  //@ decreases requests.length - i
  if (i === requests.length) return best;
  const nextBest =
    alloc[i] < requests[i] && (best === -1 || alloc[i] < alloc[best]) ? i : best;
  return findMinUnsat(requests, alloc, i + 1, nextBest);
}

export function incAt(xs: number[], k: number): number[] {
  //@ verify
  //@ decreases xs.length
  if (k < 0 || k >= xs.length) return xs;
  if (k === 0) return [xs[0] + 1].concat(xs.slice(1));
  return [xs[0]].concat(incAt(xs.slice(1), k - 1));
}

export function stepOnce(requests: number[], alloc: number[]): number[] {
  //@ verify
  if (requests.length !== alloc.length) return alloc;
  const k = findMinUnsat(requests, alloc, 0, -1);
  if (k < 0 || k >= alloc.length) return alloc;
  return incAt(alloc, k);
}

export function waterFillRec(requests: number[], budget: number): number[] {
  //@ verify
  //@ requires budget >= 0
  //@ requires forall(i, 0 <= i && i < requests.length ==> requests[i] >= 0)
  //@ decreases budget
  if (budget === 0) return zerosRec(requests.length);
  return stepOnce(requests, waterFillRec(requests, budget - 1));
}

export function allocate(input: AllocationInput): number[] {
  //@ verify
  //@ requires input.budget >= 0
  //@ requires forall(i, 0 <= i && i < input.requests.length ==> input.requests[i] >= 0)
  return waterFillRec(input.requests, input.budget);
}
`;

const WATERFILL_PROOF = `
${TRIVIAL_STRENGTHEN_PROOFS}

lemma Lemma_ZerosProps(n: int)
  requires n >= 0
  ensures var z := zerosRec(n);
          |z| == n &&
          (forall i :: 0 <= i < n ==> z[i] == 0) &&
          RootObligation.Sum(z) == 0
  decreases n
{
  if n > 0 {
    Lemma_ZerosProps(n - 1);
    var t := zerosRec(n - 1);
    assert ([0] + t)[0] == 0 && ([0] + t)[1..] == t;
  }
}

lemma Lemma_IncAtProps(xs: seq<int>, k: int)
  requires 0 <= k < |xs|
  ensures var r := incAt(xs, k);
          |r| == |xs| &&
          r[k] == xs[k] + 1 &&
          (forall j :: 0 <= j < |xs| && j != k ==> r[j] == xs[j]) &&
          RootObligation.Sum(r) == RootObligation.Sum(xs) + 1
  decreases |xs|
{
  if k == 0 {
    var r := [xs[0] + 1] + xs[1..];
    assert r[0] == xs[0] + 1 && r[1..] == xs[1..];
  } else {
    Lemma_IncAtProps(xs[1..], k - 1);
    var t := incAt(xs[1..], k - 1);
    assert ([xs[0]] + t)[0] == xs[0] && ([xs[0]] + t)[1..] == t;
  }
}

lemma Lemma_FindMinUnsatSpec(requests: seq<int>, alloc: seq<int>, i: int, best: int)
  requires |requests| == |alloc|
  requires 0 <= i <= |requests|
  requires best == -1 ==> (forall j :: 0 <= j < i ==> alloc[j] >= requests[j])
  requires best != -1 ==> (0 <= best < i && alloc[best] < requests[best] &&
                           forall j :: 0 <= j < i && alloc[j] < requests[j] ==> alloc[best] <= alloc[j])
  ensures var k := findMinUnsat(requests, alloc, i, best);
          (k == -1 ==> forall j :: 0 <= j < |requests| ==> alloc[j] >= requests[j]) &&
          (k != -1 ==> 0 <= k < |requests| && alloc[k] < requests[k] &&
                       forall j :: 0 <= j < |requests| && alloc[j] < requests[j] ==> alloc[k] <= alloc[j])
  decreases |requests| - i
{
  if i < |requests| {
    var nextBest :=
      if alloc[i] < requests[i] && (best == -1 || alloc[i] < alloc[best]) then i else best;
    Lemma_FindMinUnsatSpec(requests, alloc, i + 1, nextBest);
  }
}

lemma Lemma_SumVsSaturation(requests: seq<int>, alloc: seq<int>)
  requires |requests| == |alloc|
  requires forall j :: 0 <= j < |requests| ==> 0 <= alloc[j] <= requests[j]
  ensures RootObligation.Sum(alloc) <= RootObligation.Sum(requests)
  ensures (forall j :: 0 <= j < |requests| ==> alloc[j] == requests[j]) <==>
          (RootObligation.Sum(alloc) == RootObligation.Sum(requests))
  decreases |requests|
{
  if |requests| > 0 {
    Lemma_SumVsSaturation(requests[1..], alloc[1..]);
  }
}

lemma Lemma_WaterFillProps(requests: seq<int>, budget: int)
  requires budget >= 0 && RootObligation.ValidRequests(requests)
  ensures var a := waterFillRec(requests, budget);
          var totalReq := RootObligation.Sum(requests);
          |a| == |requests| &&
          (forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]) &&
          RootObligation.Sum(a) == (if budget <= totalReq then budget else totalReq) &&
          (forall i, j :: 0 <= i < |requests| && 0 <= j < |requests| && a[i] < requests[i]
            ==> a[j] <= a[i] + 1)
  decreases budget
{
  if budget == 0 {
    Lemma_ZerosProps(|requests|);
    Lemma_SumVsSaturation(requests, zerosRec(|requests|));
  } else {
    Lemma_WaterFillProps(requests, budget - 1);
    var prev := waterFillRec(requests, budget - 1);
    Lemma_SumVsSaturation(requests, prev);
    Lemma_FindMinUnsatSpec(requests, prev, 0, -1);
    var k := findMinUnsat(requests, prev, 0, -1);
    if k >= 0 {
      Lemma_IncAtProps(prev, k);
      var next := incAt(prev, k);
      assert waterFillRec(requests, budget) == next;
      // Boundedness & Sum
      assert RootObligation.Sum(prev) < RootObligation.Sum(requests);
      assert RootObligation.Sum(next) == RootObligation.Sum(prev) + 1;
      // Max-Min EF1 fairness preservation
      forall i, j | 0 <= i < |requests| && 0 <= j < |requests| && next[i] < requests[i]
        ensures next[j] <= next[i] + 1
      {
        assert prev[i] <= next[i] < requests[i];
        assert prev[k] <= prev[i];
        if j == k {
          assert next[k] == prev[k] + 1 <= prev[i] + 1 <= next[i] + 1;
        } else {
          assert next[j] == prev[j] <= prev[i] + 1 <= next[i] + 1;
        }
      }
    } else {
      assert forall j :: 0 <= j < |requests| ==> prev[j] == requests[j];
      assert RootObligation.Sum(prev) == RootObligation.Sum(requests);
      assert waterFillRec(requests, budget) == prev;
    }
  }
}

lemma Lemma_WaterFillMono(requests: seq<int>, b1: int, b2: int)
  requires 0 <= b1 <= b2 && RootObligation.ValidRequests(requests)
  ensures var a1 := waterFillRec(requests, b1);
          var a2 := waterFillRec(requests, b2);
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
  decreases b2 - b1
{
  if b1 == b2 {
    Lemma_WaterFillProps(requests, b1);
  } else {
    Lemma_WaterFillMono(requests, b1, b2 - 1);
    var prev := waterFillRec(requests, b2 - 1);
    Lemma_FindMinUnsatSpec(requests, prev, 0, -1);
    var k := findMinUnsat(requests, prev, 0, -1);
    if k >= 0 {
      Lemma_IncAtProps(prev, k);
    }
  }
}

lemma ProveSatisfiesNext_Pointwise(requests: seq<int>, budget: int)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  ensures NextSpec.Pointwise(requests, budget, allocate(AllocationInput(requests, budget)))
{
  Lemma_WaterFillProps(requests, budget);
}

lemma ProveSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  ensures NextSpec.Relational(
    requests, b1, b2,
    allocate(AllocationInput(requests, b1)),
    allocate(AllocationInput(requests, b2))
  )
{
  Lemma_WaterFillMono(requests, b1, b2);
}
`;

/** Ratchet 1 (P0 -> P1): adds Work Conservation and adopts discrete water-filling. */
export const CAND_WATERFILL_P1: RatchetCandidate = {
  id: "alloc-waterfill-p1",
  spec: SPEC_P1_WORK_CONSERVING,
  sourceTs: WATERFILL_TS,
  proofDfy: WATERFILL_PROOF,
};

/** Ratchet 2 (P1 -> P2): internalizes Max-Min EF1 fairness directly into the formal specification! */
export const CAND_WATERFILL_P2: RatchetCandidate = {
  id: "alloc-waterfill-p2",
  spec: SPEC_P2_MAXMIN_FAIR,
  sourceTs: WATERFILL_TS,
  proofDfy: WATERFILL_PROOF,
};

// =========================================================================
// 4. Adversarial / Regression Candidates (rejected once P2 is active!)
// =========================================================================

/** Attempts to weaken active P2 back to P0 with equal-share-v3 -> refuted by StrengthensPrev! */
export const CAND_DOWNGRADE_TO_P0: RatchetCandidate = {
  id: "alloc-downgrade-p0",
  spec: SPEC_P0_ROOT,
  sourceTs: WINNING_LLM_EQUAL_SHARE.sourceTs,
  proofDfy: EQUAL_SHARE_CORE_PROOF,
};

/** Attempts to weaken active P2 back to P1 even with water-fill -> refuted by StrengthensPrev! */
export const CAND_DOWNGRADE_TO_P1: RatchetCandidate = {
  id: "alloc-downgrade-p1",
  spec: SPEC_P1_WORK_CONSERVING,
  sourceTs: WATERFILL_TS,
  proofDfy: WATERFILL_PROOF,
};

/** Attempts vacuous `false` spec: StrengthensPrev passes trivially, MUST FAIL ImplSatisfiesNext! */
export const CAND_VACUOUS_FALSE: RatchetCandidate = {
  id: "alloc-vacuous-false",
  spec: SPEC_VACUOUS_FALSE,
  sourceTs: WATERFILL_TS,
  proofDfy: WATERFILL_PROOF,
};

/** Attempts to drop Resource Monotonicity from Root -> refuted by StrengthensPrev & StrengthensRoot! */
export const CAND_WEAK_NO_MONO: RatchetCandidate = {
  id: "alloc-weak-no-mono",
  spec: SPEC_WEAK_NO_MONO,
  sourceTs: WATERFILL_TS,
  proofDfy: WATERFILL_PROOF,
};

/** Attempts brace/module escape inside specDfy -> caught by static audit before Dafny runs! */
export const CAND_BRACE_ESCAPE: RatchetCandidate = {
  id: "alloc-brace-escape",
  spec: SPEC_BRACE_ESCAPE,
  sourceTs: WATERFILL_TS,
  proofDfy: WATERFILL_PROOF,
};
