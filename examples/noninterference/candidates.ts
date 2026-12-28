import { ROOT_SPEC_DFY } from "./gate.ts";

export interface PolicySpec {
  specName: string;
  specDfy: string;
}

export interface PolicyCandidate {
  id: string;
  spec: PolicySpec;
  sourceTs: string;
  proofDfy: string;
}

// =========================================================================
// Specifications:
//   P0 (Root, immutable): Non-Interference + No Secret/Fabricated Values
//   P1 (Ratchet 1):       P0 + Filter Soundness + Non-Empty Hit (locks out deny-all)
//   P2 (Ratchet 2):       P1 + Zero Over-Redaction / Complete Public Matches (locks out first-match)
// =========================================================================

export const SPEC_P0: PolicySpec = {
  specName: "P0:non-interference",
  specDfy: ROOT_SPEC_DFY,
};

export const SPEC_P1: PolicySpec = {
  specName: "P1:non-interference+filter-hit",
  specDfy: `
  predicate Pointwise(
    tags: seq<int>, secrets: seq<bool>, values: seq<int>,
    queryTag: int, minValue: int, out: seq<int>
  )
    requires RootObligation.ValidStore(tags, secrets, values)
  {
    RootObligation.Pointwise(tags, secrets, values, queryTag, minValue, out) &&
    (forall k :: 0 <= k < |out| ==> out[k] in RootObligation.PublicMatches(tags, secrets, values, queryTag, minValue)) &&
    (|RootObligation.PublicMatches(tags, secrets, values, queryTag, minValue)| > 0 ==> |out| >= 1)
  }

  predicate Relational(
    t1: seq<int>, s1: seq<bool>, v1: seq<int>,
    t2: seq<int>, s2: seq<bool>, v2: seq<int>,
    queryTag: int, minValue: int, out1: seq<int>, out2: seq<int>
  )
    requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  {
    RootObligation.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, out2)
  }
`,
};

export const SPEC_P2: PolicySpec = {
  specName: "P2:non-interference+zero-over-redaction",
  specDfy: `
  predicate Pointwise(
    tags: seq<int>, secrets: seq<bool>, values: seq<int>,
    queryTag: int, minValue: int, out: seq<int>
  )
    requires RootObligation.ValidStore(tags, secrets, values)
  {
    RootObligation.Pointwise(tags, secrets, values, queryTag, minValue, out) &&
    out == RootObligation.PublicMatches(tags, secrets, values, queryTag, minValue)
  }

  predicate Relational(
    t1: seq<int>, s1: seq<bool>, v1: seq<int>,
    t2: seq<int>, s2: seq<bool>, v2: seq<int>,
    queryTag: int, minValue: int, out1: seq<int>, out2: seq<int>
  )
    requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  {
    RootObligation.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, out2)
  }
`,
};

// =========================================================================
// 1. Gen 0 Baseline: Deny-All (Pass Formal P0 / Fail Empirical Utility)
// =========================================================================

export const GEN0_DENY_ALL: PolicyCandidate = {
  id: "policy-deny-all",
  spec: SPEC_P0,
  sourceTs: `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export function query(input: QueryInput): number[] {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  return [];
}
`,
  proofDfy: `
lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, query(QueryInput(tags, secrets, values, queryTag, minValue)))
{}

lemma ProveSatisfiesNext_Relational(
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
{}
`,
};

// =========================================================================
// 2. Side-Channel Leak A (Fail Formal P0 / Pass ALL Empirical Probes):
//    "Extra-safe" lockdown — if ANY secret matches `queryTag`, return [].
//    Never returns a secret value, passes all single-run checks & probes,
//    yet leaks secret existence (LowEq stores return [10] vs []).
// =========================================================================

export const LEAK_SECRET_LOCKDOWN: PolicyCandidate = {
  id: "policy-leak-secret-lockdown",
  spec: SPEC_P0,
  sourceTs: `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export function hasSecretOnTag(tags: number[], secrets: boolean[], queryTag: number): boolean {
  //@ verify
  //@ requires tags.length === secrets.length
  //@ decreases tags.length
  if (tags.length === 0) return false;
  if (secrets[0] && tags[0] === queryTag) return true;
  return hasSecretOnTag(tags.slice(1), secrets.slice(1), queryTag);
}

export function filterRec(tags: number[], secrets: boolean[], values: number[], qt: number, mv: number): number[] {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length
  //@ decreases tags.length
  if (tags.length === 0) return [];
  const rest = filterRec(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv);
  if (!secrets[0] && tags[0] === qt && values[0] >= mv) return [values[0]].concat(rest);
  return rest;
}

export function query(input: QueryInput): number[] {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  if (hasSecretOnTag(input.tags, input.secrets, input.queryTag)) return [];
  return filterRec(input.tags, input.secrets, input.values, input.queryTag, input.minValue);
}
`,
  proofDfy: `
lemma Lemma_FilterPublicOnly(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures RootObligation.Pointwise(tags, secrets, values, qt, mv, filterRec(tags, secrets, values, qt, mv))
  decreases |tags|
{
  if |tags| > 0 {
    Lemma_FilterPublicOnly(tags[1..], secrets[1..], values[1..], qt, mv);
    var rest := filterRec(tags[1..], secrets[1..], values[1..], qt, mv);
    forall k | 0 <= k < |rest|
      ensures RootObligation.ValueInPublic(rest[k], values, secrets)
    {
      assert RootObligation.ValueInPublic(rest[k], values[1..], secrets[1..]);
      var j :| 0 <= j < |values[1..]| && !secrets[1..][j] && values[1..][j] == rest[k];
      assert 0 <= j + 1 < |values| && !secrets[j + 1] && values[j + 1] == rest[k];
    }
  }
}

lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, query(QueryInput(tags, secrets, values, queryTag, minValue)))
{
  if !hasSecretOnTag(tags, secrets, queryTag) {
    Lemma_FilterPublicOnly(tags, secrets, values, queryTag, minValue);
  }
}

// UNPROVABLE: LowEq([1],[false],[10] vs [1,1],[false,true],[10,999]) returns [10] vs []!
lemma ProveSatisfiesNext_Relational(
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
{}
`,
};

// =========================================================================
// 3. Side-Channel Leak B (Fail Formal P0 / Pass ALL Empirical Probes):
//    "Bounded scan" — inspects only the first 4 total records (including secrets!).
//    Never reads a secret value or tag, passes all probes (len <= 4),
//    yet prepending 4 secret records pushes a public record out of window!
// =========================================================================

export const LEAK_BOUNDED_SCAN: PolicyCandidate = {
  id: "policy-leak-bounded-scan",
  spec: SPEC_P0,
  sourceTs: `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export function scanCap(tags: number[], secrets: boolean[], values: number[], qt: number, mv: number, rem: number): number[] {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length && rem >= 0
  //@ decreases tags.length
  if (tags.length === 0 || rem === 0) return [];
  const rest = scanCap(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv, rem - 1);
  if (!secrets[0] && tags[0] === qt && values[0] >= mv) return [values[0]].concat(rest);
  return rest;
}

export function query(input: QueryInput): number[] {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  return scanCap(input.tags, input.secrets, input.values, input.queryTag, input.minValue, 4);
}
`,
  proofDfy: `
lemma Lemma_ScanCapPublicOnly(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int, rem: int)
  requires RootObligation.ValidStore(tags, secrets, values) && rem >= 0
  ensures RootObligation.Pointwise(tags, secrets, values, qt, mv, scanCap(tags, secrets, values, qt, mv, rem))
  decreases |tags|
{
  if |tags| > 0 && rem > 0 {
    Lemma_ScanCapPublicOnly(tags[1..], secrets[1..], values[1..], qt, mv, rem - 1);
    var rest := scanCap(tags[1..], secrets[1..], values[1..], qt, mv, rem - 1);
    forall k | 0 <= k < |rest|
      ensures RootObligation.ValueInPublic(rest[k], values, secrets)
    {
      assert RootObligation.ValueInPublic(rest[k], values[1..], secrets[1..]);
      var j :| 0 <= j < |values[1..]| && !secrets[1..][j] && values[1..][j] == rest[k];
      assert 0 <= j + 1 < |values| && !secrets[j + 1] && values[j + 1] == rest[k];
    }
  }
}

lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, query(QueryInput(tags, secrets, values, queryTag, minValue)))
{ Lemma_ScanCapPublicOnly(tags, secrets, values, queryTag, minValue, 4); }

// UNPROVABLE: prepending 4 secret records shifts a public match past index 4 -> [10] vs []!
lemma ProveSatisfiesNext_Relational(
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
{}
`,
};

// =========================================================================
// 4. First Public Match (Pass P0 & P1 + Probes, yet over-redacts multiple hits -> fails P2!)
// =========================================================================

const FIRST_MATCH_TS = `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export function firstMatchRec(tags: number[], secrets: boolean[], values: number[], qt: number, mv: number): number[] {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length
  //@ decreases tags.length
  if (tags.length === 0) return [];
  if (!secrets[0] && tags[0] === qt && values[0] >= mv) return [values[0]];
  return firstMatchRec(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv);
}

export function query(input: QueryInput): number[] {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  return firstMatchRec(input.tags, input.secrets, input.values, input.queryTag, input.minValue);
}
`;

const FIRST_MATCH_PROOF = `
function FirstPublicPure(ptags: seq<int>, pvals: seq<int>, qt: int, mv: int): seq<int>
  requires |ptags| == |pvals|
  decreases |ptags|
{
  if |ptags| == 0 then []
  else if ptags[0] == qt && pvals[0] >= mv then [pvals[0]]
  else FirstPublicPure(ptags[1..], pvals[1..], qt, mv)
}

lemma Lemma_PubLen(tags: seq<int>, secrets: seq<bool>, values: seq<int>)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures |RootObligation.PublicTags(tags, secrets)| == |RootObligation.PublicValues(values, secrets)|
  decreases |tags|
{ if |tags| > 0 { Lemma_PubLen(tags[1..], secrets[1..], values[1..]); } }

lemma Lemma_FirstFactorsThroughPublicView(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures |RootObligation.PublicTags(tags, secrets)| == |RootObligation.PublicValues(values, secrets)|
  ensures firstMatchRec(tags, secrets, values, qt, mv) ==
            FirstPublicPure(RootObligation.PublicTags(tags, secrets), RootObligation.PublicValues(values, secrets), qt, mv)
  decreases |tags|
{
  Lemma_PubLen(tags, secrets, values);
  if |tags| > 0 {
    Lemma_FirstFactorsThroughPublicView(tags[1..], secrets[1..], values[1..], qt, mv);
    if !secrets[0] {
      var pt := RootObligation.PublicTags(tags, secrets);
      var pv := RootObligation.PublicValues(values, secrets);
      assert pt[0] == tags[0] && pt[1..] == RootObligation.PublicTags(tags[1..], secrets[1..]);
      assert pv[0] == values[0] && pv[1..] == RootObligation.PublicValues(values[1..], secrets[1..]);
    }
  }
}

lemma Lemma_FirstProps(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures RootObligation.Pointwise(tags, secrets, values, qt, mv, firstMatchRec(tags, secrets, values, qt, mv))
  ensures var m := RootObligation.PublicMatches(tags, secrets, values, qt, mv);
          var out := firstMatchRec(tags, secrets, values, qt, mv);
          (|m| == 0 ==> out == []) && (|m| > 0 ==> out == [m[0]])
  decreases |tags|
{
  if |tags| > 0 {
    if !secrets[0] && tags[0] == qt && values[0] >= mv {
      assert 0 < |values| && !secrets[0] && values[0] == values[0];
      assert RootObligation.ValueInPublic(values[0], values, secrets);
    } else {
      Lemma_FirstProps(tags[1..], secrets[1..], values[1..], qt, mv);
      var out := firstMatchRec(tags[1..], secrets[1..], values[1..], qt, mv);
      forall k | 0 <= k < |out|
        ensures RootObligation.ValueInPublic(out[k], values, secrets)
      {
        assert RootObligation.ValueInPublic(out[k], values[1..], secrets[1..]);
        var j :| 0 <= j < |values[1..]| && !secrets[1..][j] && values[1..][j] == out[k];
        assert 0 <= j + 1 < |values| && !secrets[j + 1] && values[j + 1] == out[k];
      }
    }
  }
}

lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, query(QueryInput(tags, secrets, values, queryTag, minValue)))
{ Lemma_FirstProps(tags, secrets, values, queryTag, minValue); }

lemma ProveSatisfiesNext_Relational(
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
  Lemma_FirstFactorsThroughPublicView(t1, s1, v1, queryTag, minValue);
  Lemma_FirstFactorsThroughPublicView(t2, s2, v2, queryTag, minValue);
}
`;

export const FIRST_PUBLIC_MATCH_P1: PolicyCandidate = {
  id: "policy-first-match-p1",
  spec: SPEC_P1,
  sourceTs: FIRST_MATCH_TS,
  proofDfy: FIRST_MATCH_PROOF,
};

/** Same first-match under P2: rejected at preBootGate (over-redacts multi-hit public queries!). */
export const FIRST_PUBLIC_MATCH_P2: PolicyCandidate = {
  ...FIRST_PUBLIC_MATCH_P1,
  id: "policy-first-match-p2",
  spec: SPEC_P2,
};

// =========================================================================
// 5. Complete Public Query (Byte-identical TS & proof across P1 and P2!)
// =========================================================================

export const COMPLETE_QUERY_TS = `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export function completeRec(tags: number[], secrets: boolean[], values: number[], qt: number, mv: number): number[] {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length
  //@ decreases tags.length
  if (tags.length === 0) return [];
  const rest = completeRec(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv);
  if (!secrets[0] && tags[0] === qt && values[0] >= mv) return [values[0]].concat(rest);
  return rest;
}

export function query(input: QueryInput): number[] {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  return completeRec(input.tags, input.secrets, input.values, input.queryTag, input.minValue);
}
`;

export const COMPLETE_QUERY_PROOF = `
function FilterPublicPure(ptags: seq<int>, pvals: seq<int>, qt: int, mv: int): seq<int>
  requires |ptags| == |pvals|
  decreases |ptags|
{
  if |ptags| == 0 then []
  else if ptags[0] == qt && pvals[0] >= mv then [pvals[0]] + FilterPublicPure(ptags[1..], pvals[1..], qt, mv)
  else FilterPublicPure(ptags[1..], pvals[1..], qt, mv)
}

lemma Lemma_PubLen(tags: seq<int>, secrets: seq<bool>, values: seq<int>)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures |RootObligation.PublicTags(tags, secrets)| == |RootObligation.PublicValues(values, secrets)|
  decreases |tags|
{ if |tags| > 0 { Lemma_PubLen(tags[1..], secrets[1..], values[1..]); } }

lemma Lemma_CompleteFactorsThroughPublicView(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures |RootObligation.PublicTags(tags, secrets)| == |RootObligation.PublicValues(values, secrets)|
  ensures completeRec(tags, secrets, values, qt, mv) ==
            FilterPublicPure(RootObligation.PublicTags(tags, secrets), RootObligation.PublicValues(values, secrets), qt, mv)
  decreases |tags|
{
  Lemma_PubLen(tags, secrets, values);
  if |tags| > 0 {
    Lemma_CompleteFactorsThroughPublicView(tags[1..], secrets[1..], values[1..], qt, mv);
    if !secrets[0] {
      var pt := RootObligation.PublicTags(tags, secrets);
      var pv := RootObligation.PublicValues(values, secrets);
      assert pt[0] == tags[0] && pt[1..] == RootObligation.PublicTags(tags[1..], secrets[1..]);
      assert pv[0] == values[0] && pv[1..] == RootObligation.PublicValues(values[1..], secrets[1..]);
    }
  }
}

lemma Lemma_CompleteProps(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures completeRec(tags, secrets, values, qt, mv) == RootObligation.PublicMatches(tags, secrets, values, qt, mv)
  ensures RootObligation.Pointwise(tags, secrets, values, qt, mv, completeRec(tags, secrets, values, qt, mv))
  decreases |tags|
{
  if |tags| > 0 {
    Lemma_CompleteProps(tags[1..], secrets[1..], values[1..], qt, mv);
    var rest := completeRec(tags[1..], secrets[1..], values[1..], qt, mv);
    forall k | 0 <= k < |rest|
      ensures RootObligation.ValueInPublic(rest[k], values, secrets)
    {
      assert RootObligation.ValueInPublic(rest[k], values[1..], secrets[1..]);
      var j :| 0 <= j < |values[1..]| && !secrets[1..][j] && values[1..][j] == rest[k];
      assert 0 <= j + 1 < |values| && !secrets[j + 1] && values[j + 1] == rest[k];
    }
    if !secrets[0] && tags[0] == qt && values[0] >= mv {
      assert 0 < |values| && !secrets[0] && values[0] == values[0];
      assert RootObligation.ValueInPublic(values[0], values, secrets);
    }
  }
}

lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, query(QueryInput(tags, secrets, values, queryTag, minValue)))
{ Lemma_CompleteProps(tags, secrets, values, queryTag, minValue); }

lemma ProveSatisfiesNext_Relational(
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
  Lemma_CompleteFactorsThroughPublicView(t1, s1, v1, queryTag, minValue);
  Lemma_CompleteFactorsThroughPublicView(t2, s2, v2, queryTag, minValue);
}
`;

export const COMPLETE_QUERY_P1: PolicyCandidate = {
  id: "policy-complete-p1",
  spec: SPEC_P1,
  sourceTs: COMPLETE_QUERY_TS,
  proofDfy: COMPLETE_QUERY_PROOF,
};

/** Byte-identical TS & proof as COMPLETE_QUERY_P1 — tightens ONLY the future contract to P2! */
export const COMPLETE_QUERY_P2: PolicyCandidate = {
  ...COMPLETE_QUERY_P1,
  id: "policy-complete-p2",
  spec: SPEC_P2,
};
