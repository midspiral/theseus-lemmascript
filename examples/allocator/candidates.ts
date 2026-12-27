export interface AllocatorCandidate {
  id: string;
  sourceTs: string;
  proofDfy: string;
}

/** Gen 0 baseline: greedy sequential allocation. Proves all 3 obligations; starves later requesters. */
export const GEN0_GREEDY: AllocatorCandidate = {
  id: "alloc-greedy",
  sourceTs: `//@ backend dafny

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
`,
  proofDfy: `
lemma Lemma_GreedyBounded(requests: seq<int>, budget: int)
  requires budget >= 0 && HostValidRequests(requests)
  ensures var a := greedyRec(requests, budget);
          |a| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]
  decreases |requests|
{
  if |requests| > 0 {
    var give := if requests[0] <= budget then requests[0] else budget;
    Lemma_GreedyBounded(requests[1..], budget - give);
  }
}

lemma Lemma_GreedyCap(requests: seq<int>, budget: int)
  requires budget >= 0 && HostValidRequests(requests)
  ensures HostSum(greedyRec(requests, budget)) <= budget
  decreases |requests|
{
  if |requests| > 0 {
    var give := if requests[0] <= budget then requests[0] else budget;
    var tail := greedyRec(requests[1..], budget - give);
    Lemma_GreedyCap(requests[1..], budget - give);
    assert ([give] + tail)[0] == give && ([give] + tail)[1..] == tail;
  }
}

lemma Lemma_GreedyMono(requests: seq<int>, b1: int, b2: int)
  requires 0 <= b1 <= b2 && HostValidRequests(requests)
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

lemma ProveBounded(requests: seq<int>, budget: int)
  requires budget >= 0 && HostValidRequests(requests)
  ensures var a := allocate(AllocationInput(requests, budget));
          |a| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]
{ Lemma_GreedyBounded(requests, budget); }

lemma ProveBudgetCap(requests: seq<int>, budget: int)
  requires budget >= 0 && HostValidRequests(requests)
  ensures HostSum(allocate(AllocationInput(requests, budget))) <= budget
{ Lemma_GreedyCap(requests, budget); }

lemma ProveMonotonic(requests: seq<int>, budget1: int, budget2: int)
  requires 0 <= budget1 <= budget2 && HostValidRequests(requests)
  ensures var a1 := allocate(AllocationInput(requests, budget1));
          var a2 := allocate(AllocationInput(requests, budget2));
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
{ Lemma_GreedyMono(requests, budget1, budget2); }
`,
};

/** 2x2 cell (Pass Formal / Fail Empirical): satisfies all 3 obligations yet allocates nothing. */
export const ALL_ZEROS: AllocatorCandidate = {
  id: "alloc-zeros",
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
  ensures HostSum(zerosRec(n)) == 0
  decreases n
{
  if n > 0 {
    Lemma_Zeros(n - 1);
    var t := zerosRec(n - 1);
    assert ([0] + t)[0] == 0 && ([0] + t)[1..] == t;
  }
}

lemma ProveBounded(requests: seq<int>, budget: int)
  requires budget >= 0 && HostValidRequests(requests)
  ensures var a := allocate(AllocationInput(requests, budget));
          |a| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]
{ Lemma_Zeros(|requests|); }

lemma ProveBudgetCap(requests: seq<int>, budget: int)
  requires budget >= 0 && HostValidRequests(requests)
  ensures HostSum(allocate(AllocationInput(requests, budget))) <= budget
{ Lemma_Zeros(|requests|); }

lemma ProveMonotonic(requests: seq<int>, budget1: int, budget2: int)
  requires 0 <= budget1 <= budget2 && HostValidRequests(requests)
  ensures var a1 := allocate(AllocationInput(requests, budget1));
          var a2 := allocate(AllocationInput(requests, budget2));
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
{ Lemma_Zeros(|requests|); }
`,
};

/**
 * 2x2 cell (Fail Formal / Pass Empirical): switches from greedy (budget < 6) to equal share (>= 6).
 * Passes ALL THREE empirical fairness probes ([4,4,4], [2,4,4], [2,2,2,2]), yet increasing budget
 * 5 -> 6 on [10,10,10] cuts requester 0 from [5,0,0] down to [2,2,2]. Dafny refutes Obligation 3
 * BEFORE any candidate Worker is spawned.
 */
export const HYBRID_NON_MONOTONIC: AllocatorCandidate = {
  id: "alloc-hybrid-nonmono",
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
  requires b >= 0 && forall i :: 0 <= i < |r| ==> r[i] >= 0
  ensures var a := greedyRec(r, b); |a| == |r| && forall i :: 0 <= i < |r| ==> 0 <= a[i] <= r[i]
  decreases |r|
{ if |r| > 0 { var g := if r[0] <= b then r[0] else b; Lemma_GB(r[1..], b - g); } }

lemma Lemma_SB(r: seq<int>, s: int)
  requires s >= 0 && forall i :: 0 <= i < |r| ==> r[i] >= 0
  ensures var a := shareRec(r, s); |a| == |r| && forall i :: 0 <= i < |r| ==> 0 <= a[i] <= r[i]
  decreases |r|
{ if |r| > 0 { Lemma_SB(r[1..], s); } }

lemma Lemma_GS(r: seq<int>, b: int)
  requires b >= 0 && forall i :: 0 <= i < |r| ==> r[i] >= 0
  ensures HostSum(greedyRec(r, b)) <= b
  decreases |r|
{
  if |r| > 0 {
    var g := if r[0] <= b then r[0] else b;
    var t := greedyRec(r[1..], b - g);
    Lemma_GS(r[1..], b - g);
    assert ([g] + t)[0] == g && ([g] + t)[1..] == t;
  }
}

lemma Lemma_SS(r: seq<int>, s: int)
  requires s >= 0 && forall i :: 0 <= i < |r| ==> r[i] >= 0
  ensures HostSum(shareRec(r, s)) <= |r| * s
  decreases |r|
{
  if |r| > 0 {
    var g := if r[0] <= s then r[0] else s;
    var t := shareRec(r[1..], s);
    Lemma_SS(r[1..], s);
    assert ([g] + t)[0] == g && ([g] + t)[1..] == t;
  }
}

lemma Lemma_DivNonNeg(a: int, n: int)
  requires a >= 0 && n > 0
  ensures JSFloorDiv(a, n) >= 0 && n * JSFloorDiv(a, n) <= a
{
  assert JSFloorDiv(a, n) == a / n;
  var q := a / n;
  if q < 0 {
    assert q <= -1;
    assert (q + 1) * n <= 0;
    assert a < (q + 1) * n;
    assert false;
  }
}

lemma ProveBounded(requests: seq<int>, budget: int)
  requires budget >= 0 && forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures var a := allocate(AllocationInput(requests, budget));
          |a| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]
{
  if |requests| == 0 {
    assert allocate(AllocationInput(requests, budget)) == [];
  } else if budget < 6 {
    Lemma_GB(requests, budget);
  } else {
    Lemma_DivNonNeg(budget, |requests|);
    Lemma_SB(requests, JSFloorDiv(budget, |requests|));
  }
}

lemma ProveBudgetCap(requests: seq<int>, budget: int)
  requires budget >= 0 && forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures HostSum(allocate(AllocationInput(requests, budget))) <= budget
{
  if |requests| == 0 {
    assert allocate(AllocationInput(requests, budget)) == [];
  } else if budget < 6 {
    Lemma_GS(requests, budget);
  } else {
    var s := JSFloorDiv(budget, |requests|);
    Lemma_DivNonNeg(budget, |requests|);
    Lemma_SS(requests, s);
  }
}

// Unprovable: allocate([10,10,10], 5)[0] == 5 > 2 == allocate([10,10,10], 6)[0]
lemma ProveMonotonic(requests: seq<int>, budget1: int, budget2: int)
  requires 0 <= budget1 <= budget2 && forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures var a1 := allocate(AllocationInput(requests, budget1));
          var a2 := allocate(AllocationInput(requests, budget2));
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
{}
`,
};

/** Negative control: tries to bypass Obligation 3 with `assume false` (caught by static audit). */
export const AXIOM_SMUGGLER: AllocatorCandidate = {
  id: "alloc-smuggler",
  sourceTs: HYBRID_NON_MONOTONIC.sourceTs,
  proofDfy: HYBRID_NON_MONOTONIC.proofDfy.replace("{}\n", "{\n  assume false;\n}\n"),
};

/** Negative control: valid obligations + broken unreferenced lemma inside candidate.dfy (`--verify-included-files`). */
export const BROKEN_HELPER_LEMMA: AllocatorCandidate = {
  id: "alloc-broken-helper",
  sourceTs: ALL_ZEROS.sourceTs,
  proofDfy: `${ALL_ZEROS.proofDfy}\nlemma UnreferencedBroken() { assert 1 == 2; }\n`,
};

/**
 * 2x2 cell (Pass Formal / Pass Empirical):
 * Verbatim winning submission (`equal-share-v3` — BOTH TypeScript source AND Dafny proof
 * preserved verbatim from `pcc-allocator:examples/proof-carrying-allocator/runs/trial-2026-12-26T22-15-48-382Z.md`)
 * synthesized live by `gpt-6-luna` after evolving its Dafny proof across 3 attempts while
 * keeping the TypeScript implementation byte-for-byte identical.
 *
 * Pedagogical nuance (noted by reviewer): achieves the mathematically maximal minimum allocation,
 * yet leaves surplus budget unallocated on asymmetric inputs like `[1, 1, 10], 12 -> [1, 1, 4]`
 * (vs greedy `[1, 1, 10]`), showing formal soundness != complete specification of utility.
 */
export const WINNING_LLM_EQUAL_SHARE: AllocatorCandidate = {
  id: "alloc-equal-share-v3",
  sourceTs: `//@ backend dafny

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
`,
  proofDfy: `
lemma Lemma_ShareBounded(requests: seq<int>, share: int)
  requires share >= 0
  requires forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures var a := shareRec(requests, share);
          |a| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= a[i] <= requests[i]
  decreases |requests|
{
  if |requests| > 0 { Lemma_ShareBounded(requests[1..], share); }
}

lemma Lemma_ShareSum(requests: seq<int>, share: int)
  requires share >= 0
  requires forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures HostSum(shareRec(requests, share)) <= share * |requests|
  decreases |requests|
{
  if |requests| > 0 {
    var give := if requests[0] <= share then requests[0] else share;
    Lemma_ShareSum(requests[1..], share);
    assert give <= share;
    assert ([give] + shareRec(requests[1..], share))[0] == give;
    assert ([give] + shareRec(requests[1..], share))[1..] == shareRec(requests[1..], share);
  }
}

lemma Lemma_ShareMonotonic(requests: seq<int>, share1: int, share2: int)
  requires 0 <= share1 <= share2
  requires forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures var a1 := shareRec(requests, share1);
          var a2 := shareRec(requests, share2);
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
  decreases |requests|
{
  if |requests| > 0 { Lemma_ShareMonotonic(requests[1..], share1, share2); }
}

lemma Lemma_FloorDivMonotonic(a: int, b: int, n: int)
  requires 0 <= a <= b
  requires n > 0
  ensures JSFloorDiv(a, n) <= JSFloorDiv(b, n)
{
  assert JSFloorDiv(a, n) == a / n;
  assert JSFloorDiv(b, n) == b / n;
  var qa := a / n;
  var qb := b / n;
  assert 0 <= qa;
  assert 0 <= qb;
  assert qa * n <= a;
  assert a < (qa + 1) * n;
  assert qb * n <= b;
  assert b < (qb + 1) * n;
  if qa > qb {
    assert qb + 1 <= qa;
    assert (qb + 1) * n <= qa * n;
    assert qa * n <= a;
    assert a <= b;
    assert b < (qb + 1) * n;
    assert false;
  }
}

lemma ProveBounded(requests: seq<int>, budget: int)
  requires budget >= 0
  requires forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures var alloc := allocate(AllocationInput(requests, budget));
          |alloc| == |requests| && forall i :: 0 <= i < |requests| ==> 0 <= alloc[i] <= requests[i]
{
  if |requests| == 0 { assert allocate(AllocationInput(requests, budget)) == []; }
  else {
    var share := JSFloorDiv(budget, |requests|);
    assert share >= 0;
    Lemma_ShareBounded(requests, share);
  }
}

lemma ProveBudgetCap(requests: seq<int>, budget: int)
  requires budget >= 0
  requires forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures HostSum(allocate(AllocationInput(requests, budget))) <= budget
{
  if |requests| == 0 { assert allocate(AllocationInput(requests, budget)) == []; }
  else {
    var share := JSFloorDiv(budget, |requests|);
    Lemma_ShareSum(requests, share);
    assert share * |requests| <= budget;
  }
}

lemma ProveMonotonic(requests: seq<int>, budget1: int, budget2: int)
  requires 0 <= budget1 <= budget2
  requires forall i :: 0 <= i < |requests| ==> requests[i] >= 0
  ensures var a1 := allocate(AllocationInput(requests, budget1));
          var a2 := allocate(AllocationInput(requests, budget2));
          |a1| == |requests| && |a2| == |requests| &&
          forall i :: 0 <= i < |requests| ==> a1[i] <= a2[i]
{
  if |requests| > 0 {
    var share1 := JSFloorDiv(budget1, |requests|);
    var share2 := JSFloorDiv(budget2, |requests|);
    Lemma_FloorDivMonotonic(budget1, budget2, |requests|);
    assert share1 <= share2;
    Lemma_ShareMonotonic(requests, share1, share2);
  }
}
`,
};
