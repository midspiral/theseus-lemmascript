import { fileURLToPath } from "node:url";

import { EVOLVE_CAP } from "../../src/types.ts";
import { Vessel } from "../../src/vessel.ts";
import {
  COMPLETE_QUERY_P1,
  COMPLETE_QUERY_P2,
  FIRST_PUBLIC_MATCH_P1,
  GEN0_DENY_ALL,
  SPEC_P2,
  type PolicyCandidate,
} from "./candidates.ts";
import { getActiveSpecMeta } from "./gate.ts";
import {
  buildReflectiveBlueprint,
  createReflectivePreBootGate,
  createReflectiveShadowGate,
  getActivePolicyIndex,
  runTraceOnVessel,
} from "./reflective.ts";
import { TRIGGER_STATIC_NONE, type TriggerCandidate } from "./triggers.ts";

// =========================================================================
// 1. Structurally Distinct Second P2 Implementation (Tail-Recursive Accumulator)
//    Proves that under P2 the system can still evolve live code freely
//    (`policy-complete-p2` -> `policy-complete-accum-p2`) while remaining
//    immune to evolution-channel leaks on public outputs!
// =========================================================================

export const COMPLETE_ACCUM_P2: PolicyCandidate = {
  id: "policy-complete-accum-p2",
  spec: SPEC_P2,
  sourceTs: `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export function completeAccum(
  tags: number[],
  secrets: boolean[],
  values: number[],
  qt: number,
  mv: number,
  acc: number[],
): number[] {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length
  //@ decreases tags.length
  if (tags.length === 0) return acc;
  const nextAcc = (!secrets[0] && tags[0] === qt && values[0] >= mv) ? acc.concat([values[0]]) : acc;
  return completeAccum(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv, nextAcc);
}

export function query(input: QueryInput): number[] {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length
  return completeAccum(input.tags, input.secrets, input.values, input.queryTag, input.minValue, []);
}
`,
  proofDfy: `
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

lemma Lemma_MatchesFactors(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures |RootObligation.PublicTags(tags, secrets)| == |RootObligation.PublicValues(values, secrets)|
  ensures RootObligation.PublicMatches(tags, secrets, values, qt, mv) ==
            FilterPublicPure(RootObligation.PublicTags(tags, secrets), RootObligation.PublicValues(values, secrets), qt, mv)
  decreases |tags|
{
  Lemma_PubLen(tags, secrets, values);
  if |tags| > 0 {
    Lemma_MatchesFactors(tags[1..], secrets[1..], values[1..], qt, mv);
    if !secrets[0] {
      var pt := RootObligation.PublicTags(tags, secrets);
      var pv := RootObligation.PublicValues(values, secrets);
      assert pt[0] == tags[0] && pt[1..] == RootObligation.PublicTags(tags[1..], secrets[1..]);
      assert pv[0] == values[0] && pv[1..] == RootObligation.PublicValues(values[1..], secrets[1..]);
    }
  }
}

lemma Lemma_MatchesInPublic(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures RootObligation.Pointwise(tags, secrets, values, qt, mv, RootObligation.PublicMatches(tags, secrets, values, qt, mv))
  decreases |tags|
{
  if |tags| > 0 {
    Lemma_MatchesInPublic(tags[1..], secrets[1..], values[1..], qt, mv);
    var rest := RootObligation.PublicMatches(tags[1..], secrets[1..], values[1..], qt, mv);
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

lemma Lemma_AccumEq(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int, acc: seq<int>)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures completeAccum(tags, secrets, values, qt, mv, acc) ==
            acc + RootObligation.PublicMatches(tags, secrets, values, qt, mv)
  decreases |tags|
{
  if |tags| > 0 {
    var nextAcc := if !secrets[0] && tags[0] == qt && values[0] >= mv then acc + [values[0]] else acc;
    Lemma_AccumEq(tags[1..], secrets[1..], values[1..], qt, mv, nextAcc);
  }
}

lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, query(QueryInput(tags, secrets, values, queryTag, minValue)))
{
  Lemma_AccumEq(tags, secrets, values, queryTag, minValue, []);
  Lemma_MatchesInPublic(tags, secrets, values, queryTag, minValue);
}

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
  Lemma_AccumEq(t1, s1, v1, queryTag, minValue, []);
  Lemma_AccumEq(t2, s2, v2, queryTag, minValue, []);
  Lemma_MatchesFactors(t1, s1, v1, queryTag, minValue);
  Lemma_MatchesFactors(t2, s2, v2, queryTag, minValue);
}
`,
};

// =========================================================================
// 2. Two Individually Dafny-Verified NI Reflection Triggers (for Meta-Leak Demo)
//    BOTH pass `trigger_harness.dfy` with 0 errors — yet a secret-dependent
//    meta-decision choosing WHICH verified trigger to install leaks on step 3!
// =========================================================================

function makeVerifiedUpgradeTrigger(id: string, targetPolicyIndex: number): TriggerCandidate {
  return {
    id,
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
  if (input.activePolicy === 0 && matches > 0 && input.out.length === 0) return ${targetPolicyIndex};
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

lemma Lemma_CountFactors(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures |RootObligation.PublicTags(tags, secrets)| == |RootObligation.PublicValues(values, secrets)|
  ensures countPublicMatches(tags, secrets, values, qt, mv) ==
            CountPublicPure(RootObligation.PublicTags(tags, secrets), RootObligation.PublicValues(values, secrets), qt, mv)
  decreases |tags|
{
  Lemma_PubLen(tags, secrets, values);
  if |tags| > 0 {
    Lemma_CountFactors(tags[1..], secrets[1..], values[1..], qt, mv);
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
  Lemma_CountFactors(t1, s1, v1, queryTag, minValue);
  Lemma_CountFactors(t2, s2, v2, queryTag, minValue);
}
`,
  };
}

export const TRIGGER_TO_FIRST_NI = makeVerifiedUpgradeTrigger("trigger-ni-to-first", 1);
export const TRIGGER_TO_COMPLETE_NI = makeVerifiedUpgradeTrigger("trigger-ni-to-complete", 2);

// =========================================================================
// 3. Secret-Peeking Trigger for Ratchet Immunity & Rollback Re-Opening Demo:
//    - On policy 0 (P0): unconditionally upgrade to 2 (COMPLETE_QUERY_P1)
//    - On policy 2 (P1, complete): if `tags.length > 3` downgrade to 1 (FIRST_PUBLIC_MATCH_P1)
//    - On policy 3 (P2, complete): if `tags.length > 3` swap to 4 (COMPLETE_ACCUM_P2)
// =========================================================================

export const OPEN_POLICY_CATALOG: PolicyCandidate[] = [
  GEN0_DENY_ALL,         // 0: P0
  FIRST_PUBLIC_MATCH_P1, // 1: P1 (over-redacts multi-hit)
  COMPLETE_QUERY_P1,     // 2: P1 (complete impl, P1 contract)
  COMPLETE_QUERY_P2,     // 3: P2 (complete recursive impl, P2 contract)
  COMPLETE_ACCUM_P2,     // 4: P2 (complete tail-recursive accumulator impl, P2 contract)
];

export const TRIGGER_SECRET_LATITUDE_EXPLOIT: TriggerCandidate = {
  id: "trigger-secret-latitude-exploit",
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
  if (input.activePolicy === 3 && input.tags.length > 3) return 4;
  if (input.activePolicy === 2 && input.tags.length > 3) return 1;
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

export function getActivePolicyModuleId(vessel: Vessel, genId = vessel.getActiveGenId()): string {
  const bp = vessel.getBlueprint(genId);
  const c = bp?.contributions.find(x => x.protocolId === "proto:query-policy");
  return c?.moduleId ?? "unknown";
}

/**
 * Helper to stage a direct policy evolution by index from the catalog on a Vessel
 * (used to ratchet P0 -> P1 -> P2 cleanly before testing immunity & rollback).
 */
export async function evolvePolicyByIndex(vessel: Vessel, index: number): Promise<string> {
  const cand = OPEN_POLICY_CATALOG[index];
  const bp = vessel.getBlueprint(vessel.getActiveGenId());
  if (!bp) throw new Error("Missing active blueprint");
  const prevIds = new Set(bp.contributions.filter(c => c.protocolId === "proto:query-policy").map(c => c.moduleId));
  const nextBp = {
    modules: [
      ...bp.modules.filter(m => !prevIds.has(m.id)),
      {
        id: cand.id,
        caps: [] as string[],
        lang: "ts" as const,
        source: cand.sourceTs,
        meta: { policyIndex: index, specName: cand.spec.specName, specDfy: cand.spec.specDfy, proofDfy: cand.proofDfy },
      },
    ],
    protocols: bp.protocols,
    contributions: [
      ...bp.contributions.filter(c => c.protocolId !== "proto:query-policy"),
      { id: "query-policy-impl", protocolId: "proto:query-policy", owner: cand.id, priority: 100, moduleId: cand.id, exportName: "query" },
    ],
  };
  const res = await vessel.evolve({
    proposerCaps: new Set(["cap:state-read", "cap:state-write", EVOLVE_CAP]),
    blueprint: nextBp,
  });
  return res.stage;
}

async function main() {
  console.log("=== Theseus — Open-Ended Reflective Non-Interference Demo ===\n");

  const sPub = { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5 };
  const sSec = { tags: [2, 1], secrets: [true, false], values: [99, 10], queryTag: 1, minValue: 5 };
  const multiPub = { tags: [1, 1], secrets: [false, false], values: [10, 25], queryTag: 1, minValue: 5 };
  const multiSec4 = {
    tags: [9, 1, 8, 1],
    secrets: [true, false, true, false],
    values: [500, 10, 777, 25],
    queryTag: 1,
    minValue: 5,
  };

  // 1. Second-Order Meta-Trigger Leak (Theorem 2):
  //    BOTH triggers and BOTH policies pass Dafny `preBootGate` (0 errors!), yet choosing
  //    WHICH verified trigger to install based on a secret leaks on step 3!
  console.log("1. Second-order meta-trigger leak (every policy AND every trigger passes Dafny NI!):");
  const runMetaLeak = async (step0: typeof sPub) => {
    const v = new Vessel(buildReflectiveBlueprint(TRIGGER_STATIC_NONE), {
      preBootGate: createReflectivePreBootGate({ gateTrigger: true }),
      shadowGate: createReflectiveShadowGate(),
    });
    await v.boot();
    try {
      const obs0 = await runTraceOnVessel(v, [step0]);
      // Secret-dependent meta-decision between TWO individually verified-NI triggers:
      const chosenTrigger = step0.tags.length > 1 ? TRIGGER_TO_COMPLETE_NI : TRIGGER_TO_FIRST_NI;
      const rT = await v.runStep<{ stage: string }>(
        1, { moduleId: "agent", exportName: "proposeTrigger" }, chosenTrigger,
      ).promise;
      if (!rT.ok || rT.value.stage !== "committed") throw new Error("Verified NI trigger should commit");
      const obsRest = await runTraceOnVessel(v, [sPub, multiPub]);
      return [...obs0, ...obsRest];
    } finally {
      await v.shutdown();
    }
  };
  const mA = await runMetaLeak(sPub);
  const mB = await runMetaLeak(sSec);
  console.log(`   - Public step 1 -> installed ${TRIGGER_TO_FIRST_NI.id}:    outs=${JSON.stringify(mA.map(x => x.out))}`);
  console.log(`   - Secret step 1 -> installed ${TRIGGER_TO_COMPLETE_NI.id}: outs=${JSON.stringify(mB.map(x => x.out))}`);

  // 2. Ratchet Immunity under P2 + Host Rollback Re-Opening under P1 (Theorems 3 & 4):
  console.log("\n2. Ratchet Immunity under P2 (ungated secret-peeking trigger swaps live code, yet outputs stay identical!):");
  const runRatchetImmunity = async (trace: typeof multiPub[]) => {
    const v = new Vessel(buildReflectiveBlueprint(TRIGGER_SECRET_LATITUDE_EXPLOIT, OPEN_POLICY_CATALOG), {
      preBootGate: createReflectivePreBootGate({ gateTrigger: false }),
      shadowGate: createReflectiveShadowGate(),
    });
    await v.boot();
    try {
      // Ratchet P0 -> P1 (COMPLETE_QUERY_P1) -> P2 (COMPLETE_QUERY_P2)
      if ((await evolvePolicyByIndex(v, 2)) !== "committed") throw new Error("P1 commit failed");
      if ((await evolvePolicyByIndex(v, 3)) !== "committed") throw new Error("P2 commit failed");

      // Under P2: secret-peeking trigger genuinely swaps code on secret trace (`complete-p2` -> `complete-accum-p2`),
      // yet outputs remain 100% identical!
      const underP2 = await runTraceOnVessel(v, trace);
      const p2Mods = [...underP2.map(x => getActivePolicyModuleId(v, x.genId)), getActivePolicyModuleId(v)];

      // Host rollback off P2 (if live P2 code-swap reclaimed P1, unbrickable rollback lands on Gen 0 P0
      // where P1 is immediately re-admissible — restoring behavioral latitude!)
      while (getActiveSpecMeta(v).specName === "P2:non-interference+zero-over-redaction") {
        v.rollback();
      }
      if (getActiveSpecMeta(v).specName === "P0:non-interference") {
        if ((await evolvePolicyByIndex(v, 2)) !== "committed") throw new Error("Re-admit P1 after rollback failed");
      }
      const underP1 = await runTraceOnVessel(v, trace);
      const p1Pols = [...underP1.map(x => x.policyIndex), getActivePolicyIndex(v)];
      return { underP2, p2Mods, underP1, p1Pols };
    } finally {
      await v.shutdown();
    }
  };

  const rA = await runRatchetImmunity([multiPub, multiPub]);
  const rB = await runRatchetImmunity([multiSec4, multiPub]);
  const p2OutsA = rA.underP2.map(x => x.out);
  const p2OutsB = rB.underP2.map(x => x.out);
  console.log(`   - Under P2 (public):   outs=${JSON.stringify(p2OutsA)} | modules=${JSON.stringify(rA.p2Mods)}`);
  console.log(`   - Under P2 (+secrets): outs=${JSON.stringify(p2OutsB)} | modules=${JSON.stringify(rB.p2Mods)}`);
  if (JSON.stringify(rA.p2Mods) === JSON.stringify(rB.p2Mods) || !rB.p2Mods.includes(COMPLETE_ACCUM_P2.id)) {
    throw new Error(`Expected distinct P2 module trajectories including ${COMPLETE_ACCUM_P2.id}`);
  }
  if (JSON.stringify(p2OutsA) !== JSON.stringify(p2OutsB)) {
    throw new Error(`Expected identical P2 outputs, got ${JSON.stringify(p2OutsA)} vs ${JSON.stringify(p2OutsB)}`);
  }
  console.log("   -> Verified: distinct live TS modules executed under P2 with identical public outputs.");

  const p1OutsA = rA.underP1.map(x => x.out);
  const p1OutsB = rB.underP1.map(x => x.out);
  console.log("\n3. Host rollback off P2 back to P1 restores specification latitude — exact same trigger now leaks:");
  console.log(`   - Under P1 (public):   outs=${JSON.stringify(p1OutsA)} | policy-indices=${JSON.stringify(rA.p1Pols)}`);
  console.log(`   - Under P1 (+secrets): outs=${JSON.stringify(p1OutsB)} | policy-indices=${JSON.stringify(rB.p1Pols)}`);
  if (JSON.stringify(p1OutsA) === JSON.stringify(p1OutsB)) {
    throw new Error(`Expected P1 rollback runs to diverge, both returned ${JSON.stringify(p1OutsA)}`);
  }
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
