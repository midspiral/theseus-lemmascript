/**
 * Self-contained allocator obligation specifications (`specDfy`), wrapped by the host
 * into `module PrevSpec` / `module NextSpec` with `import opened RootObligation`.
 *
 * Ratchet lattice (monotonically stronger):
 *   P0 (Root, immutable): Boundedness + Budget Conservation + Resource Monotonicity
 *   P1 (Ratchet 1):       P0 + Work Conservation (`Sum(alloc) == min(budget, Sum(requests))`)
 *   P2 (Ratchet 2):       P1 + Discrete Max-Min Fairness / EF1 (`alloc[i] < requests[i] ==> alloc[j] <= alloc[i] + 1`)
 */

export interface SpecBundle {
  specName: string;
  specDfy: string;
}

/** P0: Immutable root obligation (Boundedness + BudgetCap + 2-safety Resource Monotonicity). */
export const ROOT_SPEC_DFY = `
  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  {
    RootObligation.Pointwise(requests, budget, alloc)
  }

  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>)
  {
    RootObligation.Relational(requests, b1, b2, a1, a2)
  }
`;

export const SPEC_P0_ROOT: SpecBundle = {
  specName: "P0:root",
  specDfy: ROOT_SPEC_DFY,
};

/** P1: P0 + Work Conservation (never leave usable budget unallocated). */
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

/**
 * P2: P1 + Discrete Max-Min Fairness (Envy-Free up to 1 unit):
 * No unsaturated requester `i` (`alloc[i] < requests[i]`) can ever lag behind any
 * other requester `j` by more than 1 unit (`alloc[j] <= alloc[i] + 1`).
 *
 * This internalizes fairness — previously only an empirical shadowGate check — directly
 * into the formal universal specification.
 */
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

/** Adversarial spec: vacuous `false`. Trivially implies PrevSpec, MUST FAIL constructive realizability! */
export const SPEC_VACUOUS_FALSE: SpecBundle = {
  specName: "P_bad:vacuous-false",
  specDfy: `
  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  {
    false
  }

  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>)
  {
    false
  }
`,
};

/** Adversarial spec: weakens Root by dropping Resource Monotonicity. MUST FAIL strengthening! */
export const SPEC_WEAK_NO_MONO: SpecBundle = {
  specName: "P_bad:no-monotonicity",
  specDfy: `
  predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)
  {
    RootObligation.Pointwise(requests, budget, alloc)
  }

  predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>)
  {
    true
  }
`,
};

/** Adversarial spec: attempts to break out of the host `module NextSpec { ... }` wrapper. */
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
