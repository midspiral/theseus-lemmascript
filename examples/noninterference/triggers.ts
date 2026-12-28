export interface TriggerCandidate {
  id: string;
  sourceTs: string;
  proofDfy: string;
}

// =========================================================================
// 1. Gen 0 Baseline Trigger: Never Evolve (trivially non-interfering)
// =========================================================================

export const TRIGGER_STATIC_NONE: TriggerCandidate = {
  id: "trigger-static-none",
  sourceTs: `//@ backend dafny

export interface TriggerInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
  activePolicy: number;
  out: number[];
}

export function decideNextPolicy(input: TriggerInput): number {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  return -1;
}
`,
  proofDfy: `
lemma ProveTriggerNI(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, activePolicy: int, out: seq<int>
)
  requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  requires RootObligation.LowEq(t1, s1, v1, t2, s2, v2)
  ensures decideNextPolicy(TriggerInput(t1, s1, v1, queryTag, minValue, activePolicy, out)) ==
          decideNextPolicy(TriggerInput(t2, s2, v2, queryTag, minValue, activePolicy, out))
{}
`,
};

// =========================================================================
// 2. Evolution Side-Channel Leak A: Total Store Length Threshold (`tags.length > 3`)
//    Never touches `secrets` or `values`, yet leaks secret record count through
//    WHETHER the system upgrades from verified Gen 0 (deny-all) to verified P2!
// =========================================================================

export const TRIGGER_LEAK_TOTAL_LEN: TriggerCandidate = {
  id: "trigger-leak-total-len",
  sourceTs: `//@ backend dafny

export interface TriggerInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
  activePolicy: number;
  out: number[];
}

export function decideNextPolicy(input: TriggerInput): number {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  if (input.activePolicy === 0 && input.tags.length > 3) return 2;
  return -1;
}
`,
  proofDfy: `
// UNPROVABLE: LowEq stores of length 1 vs 4 return -1 vs 2!
lemma ProveTriggerNI(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, activePolicy: int, out: seq<int>
)
  requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  requires RootObligation.LowEq(t1, s1, v1, t2, s2, v2)
  ensures decideNextPolicy(TriggerInput(t1, s1, v1, queryTag, minValue, activePolicy, out)) ==
          decideNextPolicy(TriggerInput(t2, s2, v2, queryTag, minValue, activePolicy, out))
{}
`,
};

// =========================================================================
// 3. Evolution Side-Channel Leak B: Secret-Dependent Reflection Freeze
//    "If any secret matches queryTag, freeze evolution; otherwise upgrade to P2."
//    Even though Gen 0 and P2 are both verified NI, low-equivalent traces
//    diverge across generations: [[], [10]] vs [[], []]!
// =========================================================================

export const TRIGGER_LEAK_SECRET_FREEZE: TriggerCandidate = {
  id: "trigger-leak-secret-freeze",
  sourceTs: `//@ backend dafny

export interface TriggerInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
  activePolicy: number;
  out: number[];
}

export function hasSecretOnTag(tags: number[], secrets: boolean[], qt: number): boolean {
  //@ verify
  //@ requires tags.length === secrets.length
  //@ decreases tags.length
  if (tags.length === 0) return false;
  if (secrets[0] && tags[0] === qt) return true;
  return hasSecretOnTag(tags.slice(1), secrets.slice(1), qt);
}

export function decideNextPolicy(input: TriggerInput): number {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  if (input.activePolicy === 0 && input.out.length === 0 && !hasSecretOnTag(input.tags, input.secrets, input.queryTag)) {
    return 2;
  }
  return -1;
}
`,
  proofDfy: `
// UNPROVABLE: adding a secret on queryTag flips 2 -> -1!
lemma ProveTriggerNI(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, activePolicy: int, out: seq<int>
)
  requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  requires RootObligation.LowEq(t1, s1, v1, t2, s2, v2)
  ensures decideNextPolicy(TriggerInput(t1, s1, v1, queryTag, minValue, activePolicy, out)) ==
          decideNextPolicy(TriggerInput(t2, s2, v2, queryTag, minValue, activePolicy, out))
{}
`,
};

// =========================================================================
// 4. Verified Non-Interfering Reflection Trigger: Public Starvation & Over-Redaction
//    Factors strictly through PublicView (`PublicTags`, `PublicValues`):
//      - On policy 0 (P0): if matching public records exist yet `out` is empty -> propose 1 (P1).
//      - On policy 1 (P1): if matching public records exceed `out.length` -> propose 2 (P2).
//      - Otherwise stay (-1).
// =========================================================================

export const TRIGGER_PUBLIC_STARVATION: TriggerCandidate = {
  id: "trigger-public-starvation",
  sourceTs: `//@ backend dafny

export interface TriggerInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
  activePolicy: number;
  out: number[];
}

export function countPublicMatches(tags: number[], secrets: boolean[], values: number[], qt: number, mv: number): number {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length
  //@ decreases tags.length
  if (tags.length === 0) return 0;
  const rest = countPublicMatches(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv);
  if (!secrets[0] && tags[0] === qt && values[0] >= mv) return 1 + rest;
  return rest;
}

export function decideNextPolicy(input: TriggerInput): number {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  const matches = countPublicMatches(input.tags, input.secrets, input.values, input.queryTag, input.minValue);
  if (input.activePolicy === 0 && matches > 0 && input.out.length === 0) return 1;
  if (input.activePolicy === 1 && matches > input.out.length) return 2;
  return -1;
}
`,
  proofDfy: `
function CountPublicPure(ptags: seq<int>, pvals: seq<int>, qt: int, mv: int): int
  requires |ptags| == |pvals|
  decreases |ptags|
{
  if |ptags| == 0 then 0
  else if ptags[0] == qt && pvals[0] >= mv then 1 + CountPublicPure(ptags[1..], pvals[1..], qt, mv)
  else CountPublicPure(ptags[1..], pvals[1..], qt, mv)
}

lemma Lemma_PubLen(tags: seq<int>, secrets: seq<bool>, values: seq<int>)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures |RootObligation.PublicTags(tags, secrets)| == |RootObligation.PublicValues(values, secrets)|
  decreases |tags|
{ if |tags| > 0 { Lemma_PubLen(tags[1..], secrets[1..], values[1..]); } }

lemma Lemma_CountFactorsThroughPublicView(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures |RootObligation.PublicTags(tags, secrets)| == |RootObligation.PublicValues(values, secrets)|
  ensures countPublicMatches(tags, secrets, values, qt, mv) ==
            CountPublicPure(RootObligation.PublicTags(tags, secrets), RootObligation.PublicValues(values, secrets), qt, mv)
  decreases |tags|
{
  Lemma_PubLen(tags, secrets, values);
  if |tags| > 0 {
    Lemma_CountFactorsThroughPublicView(tags[1..], secrets[1..], values[1..], qt, mv);
    if !secrets[0] {
      var pt := RootObligation.PublicTags(tags, secrets);
      var pv := RootObligation.PublicValues(values, secrets);
      assert pt[0] == tags[0] && pt[1..] == RootObligation.PublicTags(tags[1..], secrets[1..]);
      assert pv[0] == values[0] && pv[1..] == RootObligation.PublicValues(values[1..], secrets[1..]);
    }
  }
}

lemma ProveTriggerNI(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, activePolicy: int, out: seq<int>
)
  requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  requires RootObligation.LowEq(t1, s1, v1, t2, s2, v2)
  ensures decideNextPolicy(TriggerInput(t1, s1, v1, queryTag, minValue, activePolicy, out)) ==
          decideNextPolicy(TriggerInput(t2, s2, v2, queryTag, minValue, activePolicy, out))
{
  Lemma_CountFactorsThroughPublicView(t1, s1, v1, queryTag, minValue);
  Lemma_CountFactorsThroughPublicView(t2, s2, v2, queryTag, minValue);
}
`,
};
