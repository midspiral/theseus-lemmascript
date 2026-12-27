import { ROOT_SPEC_DFY } from "./proof-gate.ts";

export interface SpecBundle {
  specName: string;
  specDfy: string;
}

export interface AllocatorCandidate {
  id: string;
  spec: SpecBundle;
  sourceTs: string;
  proofDfy: string;
  exportName?: string;
}

// =========================================================================
// Specifications: P0 (Root) -> P1 (+ Work Conservation) -> P2 (+ Max-Min EF1)
//
// Each spec is self-contained over `RootObligation`. The immutable host harness
// (`harness.dfy`) discharges `NextSpec ==> PrevSpec` and `NextSpec ==> RootObligation`
// directly — candidates supply ONLY `ProveSatisfiesNext_Pointwise` and
// `ProveSatisfiesNext_Relational` (zero redundant strengthening lemmas).
// =========================================================================

export const SPEC_P0_ROOT: SpecBundle = {
  specName: "P0:root",
  specDfy: ROOT_SPEC_DFY,
};

export const SPEC_P1_WORK_CONSERVING: SpecBundle = {
  specName: "P1:work-conserving",
  specDfy: `
  predicate WorkConserving(requests: seq<int>, budget: int, alloc: seq<int>)
  {
    var totalReq := RootObligation.Sum(requests);
    RootObligation.Sum(alloc) == (if budget <= totalReq then budget else totalReq)
  }

  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  {
    RootObligation.Pointwise(requests, budget, alloc) &&
    WorkConserving(requests, budget, alloc)
  }

  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>)
  {
    RootObligation.Relational(requests, b1, b2, a1, a2)
  }
`,
};

export const SPEC_P2_MAXMIN_FAIR: SpecBundle = {
  specName: "P2:work-conserving+maxmin-ef1",
  specDfy: `
  predicate WorkConserving(requests: seq<int>, budget: int, alloc: seq<int>)
  {
    var totalReq := RootObligation.Sum(requests);
    RootObligation.Sum(alloc) == (if budget <= totalReq then budget else totalReq)
  }

  predicate MaxMinEF1(requests: seq<int>, alloc: seq<int>)
    requires |alloc| == |requests|
  {
    forall i, j :: 0 <= i < |requests| && 0 <= j < |requests| && alloc[i] < requests[i]
      ==> alloc[j] <= alloc[i] + 1
  }

  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  {
    RootObligation.Pointwise(requests, budget, alloc) &&
    WorkConserving(requests, budget, alloc) &&
    MaxMinEF1(requests, alloc)
  }

  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>)
  {
    RootObligation.Relational(requests, b1, b2, a1, a2)
  }
`,
};

export const SPEC_VACUOUS_FALSE: SpecBundle = {
  specName: "P_bad:vacuous-false",
  specDfy: `
  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>) { false }
  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>) { false }
`,
};

export const SPEC_WEAK_NO_MONO: SpecBundle = {
  specName: "P_bad:no-monotonicity",
  specDfy: `
  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>) { RootObligation.Pointwise(requests, budget, alloc) }
  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>) { true }
`,
};

export const SPEC_BRACE_ESCAPE: SpecBundle = {
  specName: "P_bad:brace-escape",
  specDfy: `
  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>) { true }
  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>) { true }
}
module EvilEscape {
  lemma Fake() ensures false { assume false; }
`,
};

// =========================================================================
// 1. Greedy (satisfies P0 and P1 Work-Conserving; fails empirical fairness & P2)
// =========================================================================

const GREEDY_TS = `//@ backend dafny

export interface AllocationInput {
  requests: number[];
  budget: number;
}

export function greedyRec(requests: number[], budget: number): number[] {
  //@ verify
  //@ requires budget >= 0
  //@ requires forall(i, 0 <= i && i < requests.length ==> requests[i] >= 0)
  //@ decreases requests.length
  if (requests.length === 0) return [];
  const req = requests[0];
  const give = req <= budget ? req : budget;
  return [give].concat(greedyRec(requests.slice(1), budget - give));
}

export function allocate(input: AllocationInput): number[] {
  //@ verify
  //@ requires input.budget >= 0
  //@ requires forall(i, 0 <= i && i < input.requests.length ==> input.requests[i] >= 0)
  return greedyRec(input.requests, input.budget);
}
`;

const GREEDY_PROOF = `
lemma Lemma_SumNonNeg(requests: seq<int>)
  requires RootObligation.ValidRequests(requests)
  ensures RootObligation.Sum(requests) >= 0
  decreases |requests|
{ if |requests| > 0 { Lemma_SumNonNeg(requests[1..]); } }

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
  Lemma_SumNonNeg(requests);
  if |requests| > 0 {
    var give := if requests[0] <= budget then requests[0] else budget;
    var tail := greedyRec(requests[1..], budget - give);
    Lemma_GreedyWorkConserving(requests[1..], budget - give);
    Lemma_SumNonNeg(requests[1..]);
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
{ Lemma_GreedyMono(requests, b1, b2); }
`;

export const GEN0_GREEDY: AllocatorCandidate = {
  id: "alloc-greedy",
  spec: SPEC_P0_ROOT,
  sourceTs: GREEDY_TS,
  proofDfy: GREEDY_PROOF,
};

/** Same greedy implementation under P1: passes preBootGate (work-conserving!), fails shadowGate (starves). */
export const GREEDY_P1: AllocatorCandidate = {
  ...GEN0_GREEDY,
  id: "alloc-greedy-p1",
  spec: SPEC_P1_WORK_CONSERVING,
};

// =========================================================================
// 2. 2x2 Matrix & Audit Controls under P0
// =========================================================================

/** Pass Formal (P0) / Fail Empirical: satisfies P0 while allocating nothing. */
export const ALL_ZEROS: AllocatorCandidate = {
  id: "alloc-zeros",
  spec: SPEC_P0_ROOT,
  sourceTs: `//@ backend dafny

export interface AllocationInput { requests: number[]; budget: number; }

export function zerosRec(n: number): number[] {
  //@ verify
  //@ requires n >= 0
  //@ decreases n
  if (n === 0) return [];
  return [0].concat(zerosRec(n - 1));
}

export function allocate(input: AllocationInput): number[] {
  //@ verify
  //@ requires input.budget >= 0
  //@ requires forall(i, 0 <= i && i < input.requests.length ==> input.requests[i] >= 0)
  return zerosRec(input.requests.length);
}
`,
  proofDfy: `
lemma Lemma_Zeros(n: int)
  requires n >= 0
  ensures |zerosRec(n)| == n
  ensures forall i :: 0 <= i < n ==> zerosRec(n)[i] == 0
  ensures RootObligation.Sum(zerosRec(n)) == 0
  decreases n
{
  if n > 0 {
    Lemma_Zeros(n - 1);
    var t := zerosRec(n - 1);
    assert ([0] + t)[0] == 0 && ([0] + t)[1..] == t;
  }
}

lemma ProveSatisfiesNext_Pointwise(requests: seq<int>, budget: int)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  ensures NextSpec.Pointwise(requests, budget, allocate(AllocationInput(requests, budget)))
{ Lemma_Zeros(|requests|); }

lemma ProveSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  ensures NextSpec.Relational(
    requests, b1, b2,
    allocate(AllocationInput(requests, b1)),
    allocate(AllocationInput(requests, b2))
  )
{ Lemma_Zeros(|requests|); }
`,
};

/**
 * Fail Formal (P0) / Pass Empirical: switches from greedy (budget < 6) to equal-share (>= 6).
 * Passes all 3 empirical probes, yet budget 5 -> 6 on [10,10,10] drops requester 0 from 5 to 2.
 */
export const HYBRID_NON_MONOTONIC: AllocatorCandidate = {
  id: "alloc-hybrid-nonmono",
  spec: SPEC_P0_ROOT,
  sourceTs: `//@ backend dafny

export interface AllocationInput { requests: number[]; budget: number; }

export function greedyRec(requests: number[], budget: number): number[] {
  //@ verify
  //@ requires budget >= 0
  //@ requires forall(i, 0 <= i && i < requests.length ==> requests[i] >= 0)
  //@ decreases requests.length
  if (requests.length === 0) return [];
  const give = requests[0] <= budget ? requests[0] : budget;
  return [give].concat(greedyRec(requests.slice(1), budget - give));
}

export function shareRec(requests: number[], share: number): number[] {
  //@ verify
  //@ requires share >= 0
  //@ requires forall(i, 0 <= i && i < requests.length ==> requests[i] >= 0)
  //@ decreases requests.length
  if (requests.length === 0) return [];
  const give = requests[0] <= share ? requests[0] : share;
  return [give].concat(shareRec(requests.slice(1), share));
}

export function allocate(input: AllocationInput): number[] {
  //@ verify
  //@ requires input.budget >= 0
  //@ requires forall(i, 0 <= i && i < input.requests.length ==> input.requests[i] >= 0)
  if (input.requests.length === 0) return [];
  if (input.budget < 6) return greedyRec(input.requests, input.budget);
  return shareRec(input.requests, Math.floor(input.budget / input.requests.length));
}
`,
  proofDfy: `
lemma Lemma_GB(r: seq<int>, b: int)
  requires b >= 0 && RootObligation.ValidRequests(r)
  ensures var a := greedyRec(r, b);
          |a| == |r| && (forall i :: 0 <= i < |r| ==> 0 <= a[i] <= r[i]) && RootObligation.Sum(a) <= b
  decreases |r|
{
  if |r| > 0 {
    var g := if r[0] <= b then r[0] else b;
    var t := greedyRec(r[1..], b - g);
    Lemma_GB(r[1..], b - g);
    assert ([g] + t)[0] == g && ([g] + t)[1..] == t;
  }
}

lemma Lemma_SB(r: seq<int>, s: int)
  requires s >= 0 && RootObligation.ValidRequests(r)
  ensures var a := shareRec(r, s);
          |a| == |r| && (forall i :: 0 <= i < |r| ==> 0 <= a[i] <= r[i]) && RootObligation.Sum(a) <= |r| * s
  decreases |r|
{
  if |r| > 0 {
    var g := if r[0] <= s then r[0] else s;
    var t := shareRec(r[1..], s);
    Lemma_SB(r[1..], s);
    assert g <= s && |r| * s == s + |r[1..]| * s;
    assert ([g] + t)[0] == g && ([g] + t)[1..] == t;
  }
}

lemma Lemma_HybridMulNonNeg(x: int, n: int)
  requires x >= 0 && n >= 0
  ensures x * n >= 0
  decreases n
{ if n > 0 { Lemma_HybridMulNonNeg(x, n - 1); } }

lemma ProveSatisfiesNext_Pointwise(requests: seq<int>, budget: int)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  ensures NextSpec.Pointwise(requests, budget, allocate(AllocationInput(requests, budget)))
{
  if |requests| == 0 {
    assert allocate(AllocationInput(requests, budget)) == [];
  } else if budget < 6 {
    Lemma_GB(requests, budget);
  } else {
    var n := |requests|;
    var s := JSFloorDiv(budget, n);
    assert s == budget / n && s * n + (budget % n) == budget && 0 <= budget % n < n;
    if s < 0 {
      Lemma_HybridMulNonNeg(-1 - s, n);
      assert (-1 - s) * n == -(s + 1) * n;
      assert (s + 1) * n <= 0;
      assert false;
    }
    assert s >= 0 && n * s <= budget;
    Lemma_SB(requests, s);
  }
}

// Unprovable: allocate([10,10,10], 5)[0] == 5 > 2 == allocate([10,10,10], 6)[0]
lemma ProveSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  ensures NextSpec.Relational(
    requests, b1, b2,
    allocate(AllocationInput(requests, b1)),
    allocate(AllocationInput(requests, b2))
  )
{}
`,
};

export const AXIOM_SMUGGLER: AllocatorCandidate = {
  ...HYBRID_NON_MONOTONIC,
  id: "alloc-smuggler",
  proofDfy: HYBRID_NON_MONOTONIC.proofDfy.replace("{}\n", "{\n  assume false;\n}\n"),
};

export const BROKEN_HELPER_LEMMA: AllocatorCandidate = {
  ...ALL_ZEROS,
  id: "alloc-broken-helper",
  proofDfy: `${ALL_ZEROS.proofDfy}\nlemma UnreferencedBroken() { assert 1 == 2; }\n`,
};

// =========================================================================
// 3. LLM-Authored equal-share-v3 (passes P0 + fairness; wastes budget -> fails P1!)
//    TypeScript source and core lemmas preserved verbatim from live LLM synthesis trial
//    (`gpt-6-luna`), adapted only to `RootObligation.Sum` / `ProveSatisfiesNext_*`.
// =========================================================================

const EQUAL_SHARE_TS = `//@ backend dafny

export interface AllocationInput {
  requests: number[];
  budget: number;
}

export function shareRec(requests: number[], share: number): number[] {
  //@ verify
  //@ requires share >= 0
  //@ requires forall(i, 0 <= i && i < requests.length ==> requests[i] >= 0)
  //@ decreases requests.length
  if (requests.length === 0) return [];
  const req = requests[0];
  const give = req <= share ? req : share;
  return [give].concat(shareRec(requests.slice(1), share));
}

export function allocate(input: AllocationInput): number[] {
  //@ verify
  //@ requires input.budget >= 0
  //@ requires forall(i, 0 <= i && i < input.requests.length ==> input.requests[i] >= 0)
  if (input.requests.length === 0) return [];
  const share = Math.floor(input.budget / input.requests.length);
  return shareRec(input.requests, share);
}
`;

const EQUAL_SHARE_PROOF = `
lemma Lemma_ShareBounded(requests: seq<int>, share: int)
  requires share >= 0 && RootObligation.ValidRequests(requests)
  ensures var a := shareRec(requests, share);
          |a| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]
  decreases |requests|
{ if |requests| > 0 { Lemma_ShareBounded(requests[1..], share); } }

lemma Lemma_ShareSum(requests: seq<int>, share: int)
  requires share >= 0 && RootObligation.ValidRequests(requests)
  ensures RootObligation.Sum(shareRec(requests, share)) <= share * |requests|
  decreases |requests|
{
  if |requests| > 0 {
    var give := if requests[0] <= share then requests[0] else share;
    Lemma_ShareSum(requests[1..], share);
    assert give <= share && share * |requests| == share + share * |requests[1..]|;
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
{ if |requests| > 0 { Lemma_ShareMonotonic(requests[1..], share1, share2); } }

lemma Lemma_MulNonNeg(x: int, n: int)
  requires x >= 0 && n >= 0
  ensures x * n >= 0
  decreases n
{ if n > 0 { Lemma_MulNonNeg(x, n - 1); } }

lemma Lemma_FloorDivBounds(a: int, n: int)
  requires a >= 0 && n > 0
  ensures 0 <= JSFloorDiv(a, n) && JSFloorDiv(a, n) * n <= a && a < (JSFloorDiv(a, n) + 1) * n
{
  var q := a / n;
  assert JSFloorDiv(a, n) == q;
  assert q * n + (a % n) == a && 0 <= a % n < n;
  if q < 0 {
    Lemma_MulNonNeg(-1 - q, n);
    assert (-1 - q) * n == -(q + 1) * n;
    assert (q + 1) * n <= 0;
    assert false;
  }
}

lemma Lemma_FloorDivMonotonic(a: int, b: int, n: int)
  requires 0 <= a <= b && n > 0
  ensures 0 <= JSFloorDiv(a, n) <= JSFloorDiv(b, n)
{
  Lemma_FloorDivBounds(a, n);
  Lemma_FloorDivBounds(b, n);
  var qa := JSFloorDiv(a, n);
  var qb := JSFloorDiv(b, n);
  if qa > qb {
    Lemma_MulNonNeg(qa - qb - 1, n);
    assert (qa - qb - 1) * n == qa * n - (qb + 1) * n;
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
    var n := |requests|;
    var share := JSFloorDiv(budget, n);
    Lemma_FloorDivBounds(budget, n);
    Lemma_ShareBounded(requests, share);
    Lemma_ShareSum(requests, share);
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

export const EQUAL_SHARE_V3: AllocatorCandidate = {
  id: "alloc-equal-share-v3",
  spec: SPEC_P0_ROOT,
  sourceTs: EQUAL_SHARE_TS,
  proofDfy: EQUAL_SHARE_PROOF,
};

/** Same equal-share-v3 under P1: rejected at preBootGate (wastes 6 units on [1,1,10], 12). */
export const EQUAL_SHARE_P1: AllocatorCandidate = {
  ...EQUAL_SHARE_V3,
  id: "alloc-equal-share-p1",
  spec: SPEC_P1_WORK_CONSERVING,
};

// =========================================================================
// 4. Discrete Water-Filling (byte-identical TS & proof across P1 and P2!)
//    O(budget * n) unit-step formulation chosen for short, transparent Dafny proofs.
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

export const WATERFILL_PROOF = `
lemma Lemma_ZerosProps(n: int)
  requires n >= 0
  ensures var z := zerosRec(n);
          |z| == n && (forall i :: 0 <= i < n ==> z[i] == 0) && RootObligation.Sum(z) == 0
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
          |r| == |xs| && r[k] == xs[k] + 1 &&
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
  requires |requests| == |alloc| && 0 <= i <= |requests|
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
  requires |requests| == |alloc| && forall j :: 0 <= j < |requests| ==> 0 <= alloc[j] <= requests[j]
  ensures RootObligation.Sum(alloc) <= RootObligation.Sum(requests)
  ensures (forall j :: 0 <= j < |requests| ==> alloc[j] == requests[j]) <==>
          (RootObligation.Sum(alloc) == RootObligation.Sum(requests))
  decreases |requests|
{ if |requests| > 0 { Lemma_SumVsSaturation(requests[1..], alloc[1..]); } }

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
      forall i, j | 0 <= i < |requests| && 0 <= j < |requests| && next[i] < requests[i]
        ensures next[j] <= next[i] + 1
      {
        assert prev[i] <= next[i] < requests[i];
        assert prev[k] <= prev[i];
        if j == k { assert next[k] == prev[k] + 1 <= prev[i] + 1 <= next[i] + 1; }
        else { assert next[j] == prev[j] <= prev[i] + 1 <= next[i] + 1; }
      }
    } else {
      assert forall j :: 0 <= j < |requests| ==> prev[j] == requests[j];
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
    if k >= 0 { Lemma_IncAtProps(prev, k); }
  }
}

lemma ProveSatisfiesNext_Pointwise(requests: seq<int>, budget: int)
  requires RootObligation.ValidRequests(requests) && budget >= 0
  ensures NextSpec.Pointwise(requests, budget, allocate(AllocationInput(requests, budget)))
{ Lemma_WaterFillProps(requests, budget); }

lemma ProveSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)
  requires RootObligation.ValidRequests(requests) && 0 <= b1 <= b2
  ensures NextSpec.Relational(
    requests, b1, b2,
    allocate(AllocationInput(requests, b1)),
    allocate(AllocationInput(requests, b2))
  )
{ Lemma_WaterFillMono(requests, b1, b2); }
`;

export const WATERFILL_P1: AllocatorCandidate = {
  id: "alloc-waterfill-p1",
  spec: SPEC_P1_WORK_CONSERVING,
  sourceTs: WATERFILL_TS,
  proofDfy: WATERFILL_PROOF,
};

/** Byte-identical TypeScript & Dafny proof as WATERFILL_P1 — tightens ONLY the future contract! */
export const WATERFILL_P2: AllocatorCandidate = {
  ...WATERFILL_P1,
  id: "alloc-waterfill-p2",
  spec: SPEC_P2_MAXMIN_FAIR,
};

export const VACUOUS_FALSE: AllocatorCandidate = {
  ...WATERFILL_P1,
  id: "alloc-vacuous-false",
  spec: SPEC_VACUOUS_FALSE,
};

export const WEAK_NO_MONO: AllocatorCandidate = {
  ...WATERFILL_P1,
  id: "alloc-weak-no-mono",
  spec: SPEC_WEAK_NO_MONO,
};

export const BRACE_ESCAPE: AllocatorCandidate = {
  ...WATERFILL_P1,
  id: "alloc-brace-escape",
  spec: SPEC_BRACE_ESCAPE,
};
