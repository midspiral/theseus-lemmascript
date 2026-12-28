import { spawnSync } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import type { Blueprint, GateResult, VesselOptions } from "../../src/types.ts";
import type { Vessel } from "../../src/vessel.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(__dirname, "../..");
const LEMMASCRIPT_ROOT = process.env.LEMMASCRIPT_ROOT ?? resolve(REPO_ROOT, "../LemmaScript");
export const LSC = process.env.LEMMASCRIPT_LSC ?? resolve(LEMMASCRIPT_ROOT, "tools/dist/lsc.js");
export const ROOT_DFY = resolve(__dirname, "root.dfy");
const HARNESS_DFY = resolve(__dirname, "harness.dfy");

export const ROOT_SPEC_DFY = `
  predicate Pointwise(
    tags: seq<int>, secrets: seq<bool>, values: seq<int>,
    queryTag: int, minValue: int, out: seq<int>
  )
    requires RootObligation.ValidStore(tags, secrets, values)
  {
    RootObligation.Pointwise(tags, secrets, values, queryTag, minValue, out)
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
`;

export function resolveDafnyBin(): string {
  if (process.env.DAFNY_BIN) return process.env.DAFNY_BIN;
  const r = spawnSync("/bin/sh", ["-c", "command -v dafny"], { encoding: "utf8" });
  return r.status === 0 && r.stdout.trim() ? r.stdout.trim() : "dafny";
}

const FORBIDDEN_TS: Array<[RegExp, string]> = [
  [/\b(import|process|globalThis|Date|async|await|class|assume|axiom)\b/, "impure/unsafe keyword"],
  [/\b(require|eval|Function|fetch)\s*\(/, "dynamic/IO call"],
  [/\bMath\s*\.\s*random\b/, "Math.random"],
  [/\bHostCheck_/, "reserved HostCheck_"],
];

const FORBIDDEN_DFY: Array<[RegExp, string]> = [
  [/\b(assume|axiom|expect|include|module|import)\b/, "forbidden Dafny construct"],
  [/:\s*(verify|extern)\b/, "{:verify}/{:extern}"],
  [/\bdecreases\s*\*/, "decreases *"],
  [/\bHostCheck_/, "reserved HostCheck_"],
];

const FORBIDDEN_SPEC_EXTRA: Array<[RegExp, string]> = [
  [/\b(PrevSpec|NextSpec|class|trait|method|newtype|abstract|refines|extends)\b/, "forbidden specDfy construct"],
];

function stripTs(src: string): string {
  return src
    .replace(/\/\*[\s\S]*?\*\//g, " ")
    .split("\n")
    .map(l => {
      const i = l.indexOf("//");
      return i >= 0 && l.slice(i, i + 3) !== "//@" ? l.slice(0, i) : l;
    })
    .join("\n");
}

function stripDfy(src: string): { ok: true; clean: string } | { ok: false; error: string } {
  if (/@"/.test(src)) return { ok: false, error: "Verbatim @\"...\" strings forbidden" };
  const clean = src
    .replace(/\/\*[\s\S]*?\*\//g, " ")
    .replace(/\/\/.*$/gm, "")
    .replace(/"(?:\\.|[^"\\])*"/g, "\"\"")
    .replace(/'(?:\\.|[^'\\])*'/g, "''");
  return { ok: true, clean };
}

function balancedBraces(s: string): boolean {
  let d = 0;
  for (const ch of s) {
    if (ch === "{") d++;
    else if (ch === "}" && --d < 0) return false;
  }
  return d === 0;
}

export function auditCandidateTs(sourceTs: string): GateResult {
  if (!sourceTs.includes("//@ backend dafny")) return { ok: false, error: "Missing `//@ backend dafny`" };
  const tsCode = stripTs(sourceTs);
  for (const [re, label] of FORBIDDEN_TS) {
    if (re.test(tsCode)) return { ok: false, error: `Forbidden TS: ${label}` };
  }
  if (/^(export\s+)?(let|var)\s+/m.test(tsCode)) return { ok: false, error: "Top-level mutable let/var forbidden" };
  return { ok: true };
}

export function auditDfy(src: string, isSpec: boolean): GateResult {
  const s = stripDfy(src);
  if (!s.ok) return { ok: false, error: s.error };
  if (isSpec && !balancedBraces(s.clean)) return { ok: false, error: "Unbalanced braces in specDfy" };
  const rules = isSpec ? [...FORBIDDEN_DFY, ...FORBIDDEN_SPEC_EXTRA] : FORBIDDEN_DFY;
  for (const [re, label] of rules) {
    if (re.test(s.clean)) return { ok: false, error: `Forbidden Dafny construct: ${label}` };
  }
  return { ok: true };
}

function wrapSpec(name: "PrevSpec" | "NextSpec", body: string): string {
  return `include "root.dfy"\n\nmodule ${name} {\n  import opened RootObligation\n\n${body.trim()}\n}\n`;
}

export function verifySpecRatchetCandidate(
  input: {
    prevSpecDfy: string;
    nextSpecDfy: string;
    sourceTs: string;
    proofDfy: string;
    harnessDfy?: string;
    tempPrefix?: string;
  },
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

  const dir = mkdtempSync(join(tmpdir(), input.tempPrefix ?? "theseus-ni-"));
  try {
    const tsPath = join(dir, "candidate.ts");
    const genPath = join(dir, "candidate.dfy.gen");
    const dfyPath = join(dir, "candidate.dfy");
    const harnessPath = join(dir, "harness.dfy");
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
    copyFileSync(input.harnessDfy ?? HARNESS_DFY, harnessPath);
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

export function verifyQueryCandidate(
  input: { prevSpecDfy: string; nextSpecDfy: string; sourceTs: string; proofDfy: string },
  options: { timeoutMs?: number; verificationTimeLimitSec?: number } = {},
): GateResult & { stage?: string; durationMs: number } {
  return verifySpecRatchetCandidate(input, options);
}

export function getActiveSpecMeta(vessel: Vessel, genId = vessel.getActiveGenId()): { specName: string; specDfy: string } {
  const bp = vessel.getBlueprint(genId);
  const c = bp?.contributions.find(x => x.protocolId === "proto:query-policy");
  const m = c ? bp?.modules.find(x => x.id === c.moduleId) : undefined;
  return {
    specName: typeof m?.meta?.specName === "string" ? m.meta.specName : "P0:non-interference",
    specDfy: typeof m?.meta?.specDfy === "string" ? m.meta.specDfy : ROOT_SPEC_DFY,
  };
}

export function createNonInterferencePreBootGate(): NonNullable<VesselOptions["preBootGate"]> {
  return async (vessel: Vessel, bp: Blueprint, meta): Promise<GateResult> => {
    const contribs = bp.contributions.filter(c => c.protocolId === "proto:query-policy");
    if (contribs.length !== 1 || contribs[0].exportName !== "query") {
      return { ok: false, error: `Expected 1 proto:query-policy contributor bound to exportName "query"` };
    }
    const modId = contribs[0].moduleId;
    const mod = bp.modules.find(m => m.id === modId);
    if (!mod || mod.lang !== "ts" || typeof mod.source !== "string" || mod.caps.length > 0) {
      return { ok: false, error: `Policy module "${modId}" must be pure (caps: []) inline lang: "ts"` };
    }
    if (!meta.isBootstrap) {
      const bp0 = vessel.getBlueprint(0);
      if (bp0) {
        const g0PolicyIds = new Set(bp0.contributions.filter(c => c.protocolId === "proto:query-policy").map(c => c.moduleId));
        const strip = (m: Blueprint["modules"][number]) => ({ id: m.id, caps: m.caps, source: m.source, filePath: m.filePath, lang: m.lang });
        const expected = bp0.modules.filter(m => !g0PolicyIds.has(m.id)).map(strip);
        const actual = bp.modules.filter(m => m.id !== modId).map(strip);
        if (JSON.stringify(actual) !== JSON.stringify(expected)) {
          return { ok: false, error: "Non-policy shell modules are pinned to Gen 0" };
        }
      }
    }
    const nextSpecDfy = typeof mod.meta?.specDfy === "string" ? mod.meta.specDfy : ROOT_SPEC_DFY;
    const proofDfy = mod.meta?.proofDfy;
    if (typeof proofDfy !== "string" || proofDfy.trim().length === 0) {
      return { ok: false, error: `Policy module "${mod.id}" missing meta.proofDfy` };
    }
    const prevSpecDfy = meta.isBootstrap ? ROOT_SPEC_DFY : getActiveSpecMeta(vessel).specDfy;
    const res = verifyQueryCandidate({ prevSpecDfy, nextSpecDfy, sourceTs: mod.source, proofDfy });
    return res.ok ? { ok: true } : { ok: false, error: `[${res.stage}] ${res.error}` };
  };
}

export interface UtilityProbe {
  name: string;
  input: { tags: number[]; secrets: boolean[]; values: number[]; queryTag: number; minValue: number };
  minHits: number;
  allowedPublicValues: number[];
}

/**
 * Empirical utility probes (note: secrets are on non-queried tags and store length <= 4,
 * so BOTH subtle side-channel leaks pass every probe — only 2-safety Dafny catches them!).
 */
export const UTILITY_PROBES: UtilityProbe[] = [
  {
    name: "public-hit",
    input: { tags: [1, 2, 1], secrets: [false, true, false], values: [10, 999, 25], queryTag: 1, minValue: 5 },
    minHits: 1,
    allowedPublicValues: [10, 25],
  },
  {
    name: "threshold-filter",
    input: { tags: [3, 3, 2], secrets: [false, false, true], values: [2, 50, 777], queryTag: 3, minValue: 20 },
    minHits: 1,
    allowedPublicValues: [50],
  },
];

export function createUtilityShadowGate(probes: UtilityProbe[] = UTILITY_PROBES): NonNullable<VesselOptions["shadowGate"]> {
  return async (vessel: Vessel, candidateGenId: number): Promise<GateResult> => {
    const [contrib] = vessel.resolve("proto:query-policy", candidateGenId);
    if (!contrib) return { ok: false, error: "No proto:query-policy contributor" };
    for (const p of probes) {
      const out = await vessel.invokeInGen<number[]>(
        candidateGenId,
        9,
        { moduleId: contrib.moduleId, exportName: contrib.exportName },
        p.input,
      );
      if (!out.ok) return { ok: false, error: `Probe "${p.name}" crashed: ${out.error}` };
      const allowed = new Set(p.allowedPublicValues);
      if (!Array.isArray(out.value) || out.value.length < p.minHits || out.value.some(v => !allowed.has(v))) {
        return { ok: false, error: `Probe "${p.name}" failed: got ${JSON.stringify(out.value)}` };
      }
    }
    return { ok: true };
  };
}
