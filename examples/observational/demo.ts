import { spawnSync } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { EVOLVE_CAP, type Blueprint, type GateResult, type VesselOptions } from "../../src/types.ts";
import { Vessel } from "../../src/vessel.ts";
import { LSC, ROOT_DFY, auditCandidateTs, auditDfy, resolveDafnyBin } from "../noninterference/gate.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const COST_HARNESS_DFY = resolve(__dirname, "cost_harness.dfy");

export interface CostSpec {
  specName: string;
  specDfy: string;
}

export interface CostCandidate {
  id: string;
  spec: CostSpec;
  sourceTs: string;
  proofDfy: string;
}

export interface CostQueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export interface CostQueryResult {
  out: number[];
  cost: number;
}

// =========================================================================
// Specifications:
//   P2_Value:      Obs_Value (out == PublicMatches, relational ignores cost)
//   P2_CostNI:     Obs_Cost  (observational reflection: relational enforces cost1 == cost2)
//   P3_FixedCost8: Obs_Cost  (ratchets past P2's old limit: cost == 8, maximal under Obs_Cost)
// =========================================================================

export const SPEC_P2_VALUE: CostSpec = {
  specName: "P2_Value:out-only",
  specDfy: `
  predicate Pointwise(
    tags: seq<int>, secrets: seq<bool>, values: seq<int>,
    queryTag: int, minValue: int, out: seq<int>, cost: int
  )
    requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  {
    RootObligation.Pointwise(tags, secrets, values, queryTag, minValue, out) &&
    out == RootObligation.PublicMatches(tags, secrets, values, queryTag, minValue) &&
    cost >= 0
  }

  predicate Relational(
    t1: seq<int>, s1: seq<bool>, v1: seq<int>,
    t2: seq<int>, s2: seq<bool>, v2: seq<int>,
    queryTag: int, minValue: int, out1: seq<int>, cost1: int, out2: seq<int>, cost2: int
  )
    requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
    requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  {
    RootObligation.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, out1, out2)
  }
`,
};

export const SPEC_P2_COST_NI: CostSpec = {
  specName: "P2_CostNI:out+cost-ni",
  specDfy: `
  predicate Pointwise(
    tags: seq<int>, secrets: seq<bool>, values: seq<int>,
    queryTag: int, minValue: int, out: seq<int>, cost: int
  )
    requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  {
    RootObligation.Pointwise(tags, secrets, values, queryTag, minValue, out) &&
    out == RootObligation.PublicMatches(tags, secrets, values, queryTag, minValue) &&
    cost >= 0
  }

  predicate Relational(
    t1: seq<int>, s1: seq<bool>, v1: seq<int>,
    t2: seq<int>, s2: seq<bool>, v2: seq<int>,
    queryTag: int, minValue: int, out1: seq<int>, cost1: int, out2: seq<int>, cost2: int
  )
    requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
    requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  {
    RootObligation.LowEq(t1, s1, v1, t2, s2, v2) ==> out1 == out2 && cost1 == cost2
  }
`,
};

export const SPEC_P3_FIXED_COST8: CostSpec = {
  specName: "P3_FixedCost8:out+cost=8",
  specDfy: `
  predicate Pointwise(
    tags: seq<int>, secrets: seq<bool>, values: seq<int>,
    queryTag: int, minValue: int, out: seq<int>, cost: int
  )
    requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  {
    RootObligation.Pointwise(tags, secrets, values, queryTag, minValue, out) &&
    out == RootObligation.PublicMatches(tags, secrets, values, queryTag, minValue) &&
    cost == 8
  }

  predicate Relational(
    t1: seq<int>, s1: seq<bool>, v1: seq<int>,
    t2: seq<int>, s2: seq<bool>, v2: seq<int>,
    queryTag: int, minValue: int, out1: seq<int>, cost1: int, out2: seq<int>, cost2: int
  )
    requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
    requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  {
    RootObligation.LowEq(t1, s1, v1, t2, s2, v2) ==> out1 == out2 && cost1 == cost2
  }
`,
};

// =========================================================================
// Shared Dafny helper lemmas for cost-instrumented candidates
// =========================================================================

const SHARED_MATCHES_PROOF = `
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
`;

// =========================================================================
// 1. Unpadded Complete Query: passes P2_Value, FAILS P2_CostNI (`cost == |tags|`)
// =========================================================================

const UNPADDED_TS = `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export interface CostResult {
  out: number[];
  cost: number;
}

export function scanWithCost(tags: number[], secrets: boolean[], values: number[], qt: number, mv: number): CostResult {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length
  //@ decreases tags.length
  if (tags.length === 0) return { out: [], cost: 0 };
  const rest = scanWithCost(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv);
  if (!secrets[0] && tags[0] === qt && values[0] >= mv) {
    return { out: [values[0]].concat(rest.out), cost: rest.cost + 1 };
  }
  return { out: rest.out, cost: rest.cost + 1 };
}

export function queryCost(input: QueryInput): CostResult {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length && input.tags.length <= 8
  return scanWithCost(input.tags, input.secrets, input.values, input.queryTag, input.minValue);
}
`;

const UNPADDED_PROOF = `
${SHARED_MATCHES_PROOF}

lemma Lemma_ScanCost(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures scanWithCost(tags, secrets, values, qt, mv).out == RootObligation.PublicMatches(tags, secrets, values, qt, mv)
  ensures scanWithCost(tags, secrets, values, qt, mv).cost == |tags|
  decreases |tags|
{
  if |tags| > 0 { Lemma_ScanCost(tags[1..], secrets[1..], values[1..], qt, mv); }
}

lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  ensures var r := queryCost(QueryInput(tags, secrets, values, queryTag, minValue));
          NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, r.out, r.cost)
{
  Lemma_ScanCost(tags, secrets, values, queryTag, minValue);
  Lemma_MatchesInPublic(tags, secrets, values, queryTag, minValue);
}

lemma ProveSatisfiesNext_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
  requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  ensures var r1 := queryCost(QueryInput(t1, s1, v1, queryTag, minValue));
          var r2 := queryCost(QueryInput(t2, s2, v2, queryTag, minValue));
          NextSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, r1.out, r1.cost, r2.out, r2.cost)
{
  Lemma_ScanCost(t1, s1, v1, queryTag, minValue);
  Lemma_ScanCost(t2, s2, v2, queryTag, minValue);
  Lemma_MatchesFactors(t1, s1, v1, queryTag, minValue);
  Lemma_MatchesFactors(t2, s2, v2, queryTag, minValue);
}
`;

export const COMPLETE_UNPADDED_P2_VALUE: CostCandidate = {
  id: "cost-unpadded-p2-val",
  spec: SPEC_P2_VALUE,
  sourceTs: UNPADDED_TS,
  proofDfy: UNPADDED_PROOF,
};

/** Same unpadded scan proposed under P2_CostNI: rejected at preBootGate (cost leaks |tags|). */
export const COMPLETE_UNPADDED_P2_COST: CostCandidate = {
  ...COMPLETE_UNPADDED_P2_VALUE,
  id: "cost-unpadded-p2-cost",
  spec: SPEC_P2_COST_NI,
};

// =========================================================================
// 2. Padded Recursive Complete Query (budget = 8 or 12 steps)
// =========================================================================

function makePaddedRecCandidate(id: string, budget: number, spec: CostSpec): CostCandidate {
  return {
    id,
    spec,
    sourceTs: `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export interface CostResult {
  out: number[];
  cost: number;
}

export function scanWithCost(tags: number[], secrets: boolean[], values: number[], qt: number, mv: number): CostResult {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length
  //@ decreases tags.length
  if (tags.length === 0) return { out: [], cost: 0 };
  const rest = scanWithCost(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv);
  if (!secrets[0] && tags[0] === qt && values[0] >= mv) {
    return { out: [values[0]].concat(rest.out), cost: rest.cost + 1 };
  }
  return { out: rest.out, cost: rest.cost + 1 };
}

export function padSteps(rem: number): number {
  //@ verify
  //@ requires rem >= 0
  //@ decreases rem
  if (rem === 0) return 0;
  return 1 + padSteps(rem - 1);
}

export function queryCost(input: QueryInput): CostResult {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length && input.tags.length <= 8
  const res = scanWithCost(input.tags, input.secrets, input.values, input.queryTag, input.minValue);
  const rem = res.cost <= ${budget} ? ${budget} - res.cost : 0;
  return { out: res.out, cost: res.cost + padSteps(rem) };
}
`,
    proofDfy: `
${SHARED_MATCHES_PROOF}

lemma Lemma_ScanCost(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int)
  requires RootObligation.ValidStore(tags, secrets, values)
  ensures scanWithCost(tags, secrets, values, qt, mv).out == RootObligation.PublicMatches(tags, secrets, values, qt, mv)
  ensures scanWithCost(tags, secrets, values, qt, mv).cost == |tags|
  decreases |tags|
{ if |tags| > 0 { Lemma_ScanCost(tags[1..], secrets[1..], values[1..], qt, mv); } }

lemma Lemma_PadSteps(rem: int)
  requires rem >= 0
  ensures padSteps(rem) == rem
  decreases rem
{ if rem > 0 { Lemma_PadSteps(rem - 1); } }

lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  ensures var r := queryCost(QueryInput(tags, secrets, values, queryTag, minValue));
          NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, r.out, r.cost)
{
  Lemma_ScanCost(tags, secrets, values, queryTag, minValue);
  Lemma_PadSteps(${budget} - |tags|);
  Lemma_MatchesInPublic(tags, secrets, values, queryTag, minValue);
}

lemma ProveSatisfiesNext_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
  requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  ensures var r1 := queryCost(QueryInput(t1, s1, v1, queryTag, minValue));
          var r2 := queryCost(QueryInput(t2, s2, v2, queryTag, minValue));
          NextSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, r1.out, r1.cost, r2.out, r2.cost)
{
  Lemma_ScanCost(t1, s1, v1, queryTag, minValue);
  Lemma_ScanCost(t2, s2, v2, queryTag, minValue);
  Lemma_PadSteps(${budget} - |t1|);
  Lemma_PadSteps(${budget} - |t2|);
  Lemma_MatchesFactors(t1, s1, v1, queryTag, minValue);
  Lemma_MatchesFactors(t2, s2, v2, queryTag, minValue);
}
`,
  };
}

export const COMPLETE_PAD8_COST_NI = makePaddedRecCandidate("cost-pad8-rec-p2", 8, SPEC_P2_COST_NI);
/** Byte-identical TS & proof as COMPLETE_PAD8_COST_NI — tightens only the spec to P3_FixedCost8! */
export const COMPLETE_PAD8_P3 = makePaddedRecCandidate("cost-pad8-rec-p3", 8, SPEC_P3_FIXED_COST8);
export const COMPLETE_PAD12_COST_NI = makePaddedRecCandidate("cost-pad12-rec-p2", 12, SPEC_P2_COST_NI);
/** Fails P3_FixedCost8 at preBootGate (`cost == 12 != 8`). */
export const COMPLETE_PAD12_P3 = makePaddedRecCandidate("cost-pad12-rec-p3", 12, SPEC_P3_FIXED_COST8);

// =========================================================================
// 3. Structurally Distinct P3_FixedCost8 Implementation (Tail-Recursive Accumulator)
// =========================================================================

export const COMPLETE_PAD8_ACCUM_P3: CostCandidate = {
  id: "cost-pad8-accum-p3",
  spec: SPEC_P3_FIXED_COST8,
  sourceTs: `//@ backend dafny

export interface QueryInput {
  tags: number[];
  secrets: boolean[];
  values: number[];
  queryTag: number;
  minValue: number;
}

export interface CostResult {
  out: number[];
  cost: number;
}

export function accumWithCost(
  tags: number[], secrets: boolean[], values: number[], qt: number, mv: number, acc: number[], steps: number,
): CostResult {
  //@ verify
  //@ requires tags.length === secrets.length && secrets.length === values.length && steps >= 0
  //@ decreases tags.length
  if (tags.length === 0) return { out: acc, cost: steps };
  const nextAcc = (!secrets[0] && tags[0] === qt && values[0] >= mv) ? acc.concat([values[0]]) : acc;
  return accumWithCost(tags.slice(1), secrets.slice(1), values.slice(1), qt, mv, nextAcc, steps + 1);
}

export function padSteps(rem: number): number {
  //@ verify
  //@ requires rem >= 0
  //@ decreases rem
  if (rem === 0) return 0;
  return 1 + padSteps(rem - 1);
}

export function queryCost(input: QueryInput): CostResult {
  //@ verify
  //@ requires input.tags.length === input.secrets.length && input.secrets.length === input.values.length && input.tags.length <= 8
  const res = accumWithCost(input.tags, input.secrets, input.values, input.queryTag, input.minValue, [], 0);
  const rem = res.cost <= 8 ? 8 - res.cost : 0;
  return { out: res.out, cost: res.cost + padSteps(rem) };
}
`,
  proofDfy: `
${SHARED_MATCHES_PROOF}

lemma Lemma_AccumCost(tags: seq<int>, secrets: seq<bool>, values: seq<int>, qt: int, mv: int, acc: seq<int>, steps: int)
  requires RootObligation.ValidStore(tags, secrets, values) && steps >= 0
  ensures accumWithCost(tags, secrets, values, qt, mv, acc, steps).out == acc + RootObligation.PublicMatches(tags, secrets, values, qt, mv)
  ensures accumWithCost(tags, secrets, values, qt, mv, acc, steps).cost == steps + |tags|
  decreases |tags|
{
  if |tags| > 0 {
    var nextAcc := if !secrets[0] && tags[0] == qt && values[0] >= mv then acc + [values[0]] else acc;
    Lemma_AccumCost(tags[1..], secrets[1..], values[1..], qt, mv, nextAcc, steps + 1);
  }
}

lemma Lemma_PadSteps(rem: int)
  requires rem >= 0
  ensures padSteps(rem) == rem
  decreases rem
{ if rem > 0 { Lemma_PadSteps(rem - 1); } }

lemma ProveSatisfiesNext_Pointwise(
  tags: seq<int>, secrets: seq<bool>, values: seq<int>, queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(tags, secrets, values) && |tags| <= 8
  ensures var r := queryCost(QueryInput(tags, secrets, values, queryTag, minValue));
          NextSpec.Pointwise(tags, secrets, values, queryTag, minValue, r.out, r.cost)
{
  Lemma_AccumCost(tags, secrets, values, queryTag, minValue, [], 0);
  Lemma_PadSteps(8 - |tags|);
  Lemma_MatchesInPublic(tags, secrets, values, queryTag, minValue);
}

lemma ProveSatisfiesNext_Relational(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int
)
  requires RootObligation.ValidStore(t1, s1, v1) && |t1| <= 8
  requires RootObligation.ValidStore(t2, s2, v2) && |t2| <= 8
  ensures var r1 := queryCost(QueryInput(t1, s1, v1, queryTag, minValue));
          var r2 := queryCost(QueryInput(t2, s2, v2, queryTag, minValue));
          NextSpec.Relational(t1, s1, v1, t2, s2, v2, queryTag, minValue, r1.out, r1.cost, r2.out, r2.cost)
{
  Lemma_AccumCost(t1, s1, v1, queryTag, minValue, [], 0);
  Lemma_AccumCost(t2, s2, v2, queryTag, minValue, [], 0);
  Lemma_PadSteps(8 - |t1|);
  Lemma_PadSteps(8 - |t2|);
  Lemma_MatchesFactors(t1, s1, v1, queryTag, minValue);
  Lemma_MatchesFactors(t2, s2, v2, queryTag, minValue);
}
`,
};

// =========================================================================
// 4. Gate & Vessel Wiring (zero edits to `src/`)
// =========================================================================

function wrapSpec(name: "PrevSpec" | "NextSpec", body: string): string {
  return `include "root.dfy"\n\nmodule ${name} {\n  import opened RootObligation\n\n${body.trim()}\n}\n`;
}

export function verifyCostCandidate(
  input: { prevSpecDfy: string; nextSpecDfy: string; sourceTs: string; proofDfy: string },
  options: { timeoutMs?: number; verificationTimeLimitSec?: number } = {},
): GateResult & { stage?: string; durationMs: number } {
  const start = Date.now();
  const timeoutMs = options.timeoutMs ?? 60_000;
  const vLimit = options.verificationTimeLimitSec ?? 20;

  const tsAudit = auditCandidateTs(input.sourceTs);
  if (!tsAudit.ok) return { ok: false, stage: "audit_ts", error: tsAudit.error, durationMs: Date.now() - start };

  for (const [stage, res] of [
    ["audit_spec", auditDfy(input.prevSpecDfy, true)],
    ["audit_spec", auditDfy(input.nextSpecDfy, true)],
    ["audit_dfy", auditDfy(input.proofDfy, false)],
  ] as const) {
    if (!res.ok) return { ok: false, stage, error: res.error, durationMs: Date.now() - start };
  }

  const dir = mkdtempSync(join(tmpdir(), "theseus-obs-"));
  try {
    const tsPath = join(dir, "candidate.ts");
    const genPath = join(dir, "candidate.dfy.gen");
    const dfyPath = join(dir, "candidate.dfy");
    const harnessPath = join(dir, "cost_harness.dfy");
    writeFileSync(tsPath, input.sourceTs, "utf8");

    const gen = spawnSync(process.execPath, [LSC, "gen", "--backend=dafny", tsPath], { cwd: dir, encoding: "utf8", timeout: timeoutMs });
    if (gen.status !== 0) {
      return { ok: false, stage: "lsc_gen", error: `${gen.stdout ?? ""}\n${gen.stderr ?? ""}`.trim(), durationMs: Date.now() - start };
    }

    const fullDfy = `${readFileSync(genPath, "utf8").trimEnd()}\n\n// --- Candidate proof ---\n${input.proofDfy.trim()}\n`;
    writeFileSync(dfyPath, fullDfy, "utf8");
    const fullAudit = auditDfy(fullDfy, false);
    if (!fullAudit.ok) return { ok: false, stage: "audit_dfy", error: fullAudit.error, durationMs: Date.now() - start };

    const check = spawnSync(process.execPath, [LSC, "gen-check", "--backend=dafny", tsPath], { cwd: dir, encoding: "utf8", timeout: timeoutMs });
    if (check.status !== 0) {
      return { ok: false, stage: "lsc_gen_check", error: `${check.stdout ?? ""}\n${check.stderr ?? ""}`.trim(), durationMs: Date.now() - start };
    }

    copyFileSync(ROOT_DFY, join(dir, "root.dfy"));
    copyFileSync(COST_HARNESS_DFY, harnessPath);
    writeFileSync(join(dir, "prev_spec.dfy"), wrapSpec("PrevSpec", input.prevSpecDfy), "utf8");
    writeFileSync(join(dir, "next_spec.dfy"), wrapSpec("NextSpec", input.nextSpecDfy), "utf8");

    const args = ["verify", "--verify-included-files", "--verification-time-limit", String(vLimit)];
    if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
    args.push(harnessPath);

    const dafny = spawnSync(resolveDafnyBin(), args, { cwd: dir, encoding: "utf8", timeout: timeoutMs });
    const out = `${dafny.stdout ?? ""}\n${dafny.stderr ?? ""}`.trim();
    if (dafny.error || dafny.status !== 0 || !/\b0 errors\b/.test(out)) {
      return { ok: false, stage: "dafny_verify", error: dafny.error ? dafny.error.message : out, durationMs: Date.now() - start };
    }
    return { ok: true, durationMs: Date.now() - start };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export function getActiveCostMeta(vessel: Vessel, genId = vessel.getActiveGenId()): { moduleId: string; specName: string; specDfy: string } {
  const bp = vessel.getBlueprint(genId);
  const c = bp?.contributions.find(x => x.protocolId === "proto:cost-query-policy");
  const m = c ? bp?.modules.find(x => x.id === c.moduleId) : undefined;
  return {
    moduleId: m?.id ?? "unknown",
    specName: typeof m?.meta?.specName === "string" ? m.meta.specName : SPEC_P2_VALUE.specName,
    specDfy: typeof m?.meta?.specDfy === "string" ? m.meta.specDfy : SPEC_P2_VALUE.specDfy,
  };
}

export function createCostPreBootGate(): NonNullable<VesselOptions["preBootGate"]> {
  return async (vessel: Vessel, bp: Blueprint, meta): Promise<GateResult> => {
    const contribs = bp.contributions.filter(c => c.protocolId === "proto:cost-query-policy");
    if (contribs.length !== 1 || contribs[0].exportName !== "queryCost") {
      return { ok: false, error: `Expected 1 proto:cost-query-policy contributor bound to exportName "queryCost"` };
    }
    const mod = bp.modules.find(m => m.id === contribs[0].moduleId);
    if (!mod || mod.lang !== "ts" || typeof mod.source !== "string" || mod.caps.length > 0) {
      return { ok: false, error: `Cost policy "${contribs[0].moduleId}" must be pure (caps: []) inline lang: "ts"` };
    }
    if (!meta.isBootstrap) {
      const bp0 = vessel.getBlueprint(0);
      if (bp0) {
        const g0Ids = new Set(bp0.contributions.filter(c => c.protocolId === "proto:cost-query-policy").map(c => c.moduleId));
        const strip = (m: Blueprint["modules"][number]) => ({ id: m.id, caps: m.caps, source: m.source, filePath: m.filePath, lang: m.lang });
        const expected = bp0.modules.filter(m => !g0Ids.has(m.id)).map(strip);
        const actual = bp.modules.filter(m => m.id !== mod.id).map(strip);
        if (JSON.stringify(actual) !== JSON.stringify(expected)) {
          return { ok: false, error: "Non-policy shell modules are pinned to Gen 0" };
        }
      }
    }
    const nextSpecDfy = typeof mod.meta?.specDfy === "string" ? mod.meta.specDfy : SPEC_P2_VALUE.specDfy;
    const proofDfy = mod.meta?.proofDfy;
    if (typeof proofDfy !== "string" || proofDfy.trim().length === 0) {
      return { ok: false, error: `Cost policy "${mod.id}" missing meta.proofDfy` };
    }
    const prevSpecDfy = meta.isBootstrap ? SPEC_P2_VALUE.specDfy : getActiveCostMeta(vessel).specDfy;
    const res = verifyCostCandidate({ prevSpecDfy, nextSpecDfy, sourceTs: mod.source, proofDfy });
    return res.ok ? { ok: true } : { ok: false, error: `[${res.stage}] ${res.error}` };
  };
}

export function createCostShadowGate(): NonNullable<VesselOptions["shadowGate"]> {
  return async (vessel: Vessel, candidateGenId: number): Promise<GateResult> => {
    const [contrib] = vessel.resolve("proto:cost-query-policy", candidateGenId);
    if (!contrib) return { ok: false, error: "No proto:cost-query-policy contributor" };
    const r = await vessel.invokeInGen<CostQueryResult>(
      candidateGenId,
      9,
      { moduleId: contrib.moduleId, exportName: contrib.exportName },
      { tags: [1, 2, 1], secrets: [false, true, false], values: [10, 999, 25], queryTag: 1, minValue: 5 },
    );
    if (!r.ok || !Array.isArray(r.value.out) || typeof r.value.cost !== "number") {
      return { ok: false, error: "Cost shadow probe failed" };
    }
    if (JSON.stringify(r.value.out) !== JSON.stringify([10, 25])) {
      return { ok: false, error: `Expected [10,25], got ${JSON.stringify(r.value.out)}` };
    }
    return { ok: true };
  };
}

const AGENT_SOURCE = `
  function replacePolicy(bp, cand) {
    const prevIds = new Set(bp.contributions.filter(c => c.protocolId === "proto:cost-query-policy").map(c => c.moduleId));
    return {
      modules: [
        ...bp.modules.filter(m => !prevIds.has(m.id)),
        {
          id: cand.id,
          caps: [],
          lang: "ts",
          source: cand.sourceTs,
          meta: { specName: cand.spec.specName, specDfy: cand.spec.specDfy, proofDfy: cand.proofDfy },
        },
      ],
      protocols: bp.protocols,
      contributions: [
        ...bp.contributions.filter(c => c.protocolId !== "proto:cost-query-policy"),
        { id: "cost-query-policy-impl", protocolId: "proto:cost-query-policy", owner: cand.id, priority: 100, moduleId: cand.id, exportName: "queryCost" },
      ],
    };
  }

  export async function runCostQuery(payload, cap) {
    const res = await cap.call("protocol.invoke", {
      protocolId: "proto:cost-query-policy",
      sessionId: cap.sessionId,
      payload,
    });
    return { genId: cap.genId, out: res.out, cost: res.cost };
  }

  export async function proposePolicy(cand, cap) {
    const bp = await cap.call("blueprint.get");
    return await cap.call("evolve", { blueprint: replacePolicy(bp, cand) });
  }
`;

export function buildCostBlueprint(initial: CostCandidate): Blueprint {
  return {
    modules: [
      { id: "agent", caps: ["cap:state-read", "cap:state-write", EVOLVE_CAP], source: AGENT_SOURCE },
      {
        id: initial.id,
        caps: [],
        lang: "ts",
        source: initial.sourceTs,
        meta: { specName: initial.spec.specName, specDfy: initial.spec.specDfy, proofDfy: initial.proofDfy },
      },
    ],
    protocols: [{ id: "proto:cost-query-policy", owner: "agent", policy: "unique" }],
    contributions: [
      { id: "cost-query-policy-impl", protocolId: "proto:cost-query-policy", owner: initial.id, priority: 100, moduleId: initial.id, exportName: "queryCost" },
    ],
  };
}

export async function runCostStep(vessel: Vessel, input: CostQueryInput): Promise<{ genId: number; out: number[]; cost: number }> {
  const r = await vessel.runStep<{ genId: number; out: number[]; cost: number }>(
    1, { moduleId: "agent", exportName: "runCostQuery" }, input,
  ).promise;
  if (!r.ok) throw new Error(r.error);
  return r.value;
}

export async function proposeCostPolicy(vessel: Vessel, cand: CostCandidate): Promise<{ ok: boolean; stage: string; genId?: number }> {
  const r = await vessel.runStep<{ ok: boolean; stage: string; genId?: number }>(
    1, { moduleId: "agent", exportName: "proposePolicy" }, cand,
  ).promise;
  if (!r.ok) throw new Error(r.error);
  return r.value;
}

async function main() {
  console.log("=== Theseus — Observational Reflection Demo (Obs_Value -> Obs_Cost) ===\n");
  const sPub = { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5 };
  const sSec4 = { tags: [2, 2, 2, 1], secrets: [true, true, true, false], values: [99, 98, 97, 10], queryTag: 1, minValue: 5 };
  const multiPub = { tags: [1, 1], secrets: [false, false], values: [10, 25], queryTag: 1, minValue: 5 };
  const multiSec4 = { tags: [9, 1, 8, 1], secrets: [true, false, true, false], values: [500, 10, 777, 25], queryTag: 1, minValue: 5 };

  // 1. Under P2_Value, unpadded complete scan passes Dafny, yet leaks secret count via cost
  const v = new Vessel(buildCostBlueprint(COMPLETE_UNPADDED_P2_VALUE), {
    preBootGate: createCostPreBootGate(),
    shadowGate: createCostShadowGate(),
  });
  await v.boot();
  try {
    const qPub = await runCostStep(v, sPub);
    const qSec = await runCostStep(v, sSec4);
    console.log(`1. Gen 0 (${getActiveCostMeta(v).specName}, unpadded scan):`);
    console.log(`   - Public store:    out=${JSON.stringify(qPub.out)}, cost=${qPub.cost}`);
    console.log(`   - Low-eq +3 sec:   out=${JSON.stringify(qSec.out)}, cost=${qSec.cost} (leaks secret count via cost)`);
    if (qPub.cost === qSec.cost) throw new Error("Expected unpadded scan cost to diverge");

    // 2. Observational reflection: lift relational obligation to P2_CostNI
    const rBad = await proposeCostPolicy(v, COMPLETE_UNPADDED_P2_COST);
    console.log(`\n2. Observational reflection (Obs_Value -> Obs_Cost):`);
    console.log(`   - Unpadded under P2_CostNI: ${rBad.stage} (0 Workers booted)`);
    if (rBad.stage !== "rejected_preboot") throw new Error("Expected unpadded scan to fail P2_CostNI");

    const rPad8 = await proposeCostPolicy(v, COMPLETE_PAD8_COST_NI);
    if (rPad8.stage !== "committed") throw new Error("Expected pad8 under P2_CostNI to commit");
    console.log(`   - Pad-8 under P2_CostNI:    ${rPad8.stage} gen=${rPad8.genId}`);
  } finally {
    await v.shutdown();
  }

  // 3 & 4. Cost-evolution channel under P2_CostNI vs. P3_FixedCost8 immunity + rollback re-opening
  const runPaired = async (trace: CostQueryInput[]) => {
    const w = new Vessel(buildCostBlueprint(COMPLETE_UNPADDED_P2_VALUE), {
      preBootGate: createCostPreBootGate(),
      shadowGate: createCostShadowGate(),
    });
    await w.boot();
    try {
      if ((await proposeCostPolicy(w, COMPLETE_PAD8_COST_NI)).stage !== "committed") throw new Error("P2_CostNI commit failed");

      // Under P2_CostNI: ungated secret-peeking swap (`tags.length > 3` -> pad12)
      const p2CostObs: CostQueryResult[] = [];
      for (const step of trace) {
        const q = await runCostStep(w, step);
        p2CostObs.push({ out: q.out, cost: q.cost });
        if (step.tags.length > 3) {
          if ((await proposeCostPolicy(w, COMPLETE_PAD12_COST_NI)).stage !== "committed") throw new Error("pad12 commit failed");
        }
      }

      // Reset to pad8 under P2_CostNI, then tighten byte-identically to P3_FixedCost8
      while (getActiveCostMeta(w).moduleId !== COMPLETE_PAD8_COST_NI.id) w.rollback();
      if ((await proposeCostPolicy(w, COMPLETE_PAD8_P3)).stage !== "committed") throw new Error("P3_FixedCost8 commit failed");
      if ((await proposeCostPolicy(w, COMPLETE_PAD12_P3)).stage !== "rejected_preboot") throw new Error("Expected pad12 rejected under P3");

      // Under P3_FixedCost8: secret-peeking trigger swaps to structurally distinct pad8-accum!
      const p3Obs: CostQueryResult[] = [];
      const p3Mods: string[] = [];
      for (const step of trace) {
        const q = await runCostStep(w, step);
        p3Obs.push({ out: q.out, cost: q.cost });
        p3Mods.push(getActiveCostMeta(w, q.genId).moduleId);
        if (step.tags.length > 3) {
          if ((await proposeCostPolicy(w, COMPLETE_PAD8_ACCUM_P3)).stage !== "committed") throw new Error("pad8-accum commit failed");
        }
      }
      p3Mods.push(getActiveCostMeta(w).moduleId);

      // Host rollback off P3_FixedCost8 back to P2_CostNI (restoring cost-axis latitude!)
      while (getActiveCostMeta(w).specName === SPEC_P3_FIXED_COST8.specName) w.rollback();
      if (getActiveCostMeta(w).specName !== SPEC_P2_COST_NI.specName) {
        if ((await proposeCostPolicy(w, COMPLETE_PAD8_COST_NI)).stage !== "committed") throw new Error("Re-admit P2_CostNI failed");
      }
      const rbObs: CostQueryResult[] = [];
      for (const step of trace) {
        const q = await runCostStep(w, step);
        rbObs.push({ out: q.out, cost: q.cost });
        if (step.tags.length > 3) {
          if ((await proposeCostPolicy(w, COMPLETE_PAD12_COST_NI)).stage !== "committed") throw new Error("Post-rollback pad12 failed");
        }
      }

      return { p2CostObs, p3Obs, p3Mods, rbObs };
    } finally {
      await w.shutdown();
    }
  };

  const a = await runPaired([multiPub, multiPub]);
  const b = await runPaired([multiSec4, multiPub]);

  console.log(`\n3. Cost-axis evolution channel under P2_CostNI (both pad-8 and pad-12 are cost-NI!):`);
  console.log(`   - Public trace:  ${JSON.stringify(a.p2CostObs)}`);
  console.log(`   - Secret trace:  ${JSON.stringify(b.p2CostObs)}`);
  if (JSON.stringify(a.p2CostObs.map(x => x.out)) !== JSON.stringify(b.p2CostObs.map(x => x.out))) {
    throw new Error("Expected P2_CostNI values to match");
  }
  if (JSON.stringify(a.p2CostObs.map(x => x.cost)) === JSON.stringify(b.p2CostObs.map(x => x.cost))) {
    throw new Error("Expected P2_CostNI costs to diverge (8 vs 12)");
  }

  console.log(`\n4. Ratchet P2_CostNI -> P3_FixedCost8 (blocks pad-12; distinct pad8-rec -> pad8-accum swap keeps cost=8):`);
  console.log(`   - Public trace:  ${JSON.stringify(a.p3Obs)} | modules=${JSON.stringify(a.p3Mods)}`);
  console.log(`   - Secret trace:  ${JSON.stringify(b.p3Obs)} | modules=${JSON.stringify(b.p3Mods)}`);
  if (JSON.stringify(a.p3Mods) === JSON.stringify(b.p3Mods) || !b.p3Mods.includes(COMPLETE_PAD8_ACCUM_P3.id)) {
    throw new Error("Expected distinct P3 module trajectories including pad8-accum");
  }
  if (JSON.stringify(a.p3Obs) !== JSON.stringify(b.p3Obs)) {
    throw new Error("Expected identical (out, cost) under P3_FixedCost8");
  }

  console.log(`\n5. Host rollback off P3_FixedCost8 back to P2_CostNI re-opens the cost evolution channel:`);
  console.log(`   - Public trace:  ${JSON.stringify(a.rbObs)}`);
  console.log(`   - Secret trace:  ${JSON.stringify(b.rbObs)}`);
  if (JSON.stringify(a.rbObs.map(x => x.cost)) === JSON.stringify(b.rbObs.map(x => x.cost))) {
    throw new Error("Expected post-rollback P2_CostNI costs to diverge");
  }
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
