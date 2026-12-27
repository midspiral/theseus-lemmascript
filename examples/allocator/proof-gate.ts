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
const LSC = process.env.LEMMASCRIPT_LSC ?? resolve(LEMMASCRIPT_ROOT, "tools/dist/lsc.js");
const ROOT_DFY = resolve(__dirname, "root.dfy");
const HARNESS_DFY = resolve(__dirname, "harness.dfy");

/** Default P0 root specification body wrapped by the host into `PrevSpec` / `NextSpec`. */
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

function resolveDafnyBin(): string {
  if (process.env.DAFNY_BIN) return process.env.DAFNY_BIN;
  const r = spawnSync("/bin/sh", ["-c", "command -v dafny"], { encoding: "utf8" });
  return r.status === 0 && r.stdout.trim() ? r.stdout.trim() : "dafny";
}

const FORBIDDEN_TS: Array<[RegExp, string]> = [
  [/\bimport\b/, "import"],
  [/\brequire\s*\(/, "require()"],
  [/\beval\s*\(/, "eval()"],
  [/\bFunction\s*\(/, "Function()"],
  [/\bprocess\b/, "process"],
  [/\bglobalThis\b/, "globalThis"],
  [/\bMath\s*\.\s*random\b/, "Math.random()"],
  [/\bDate\b/, "Date"],
  [/\bfetch\b/, "fetch()"],
  [/\basync\b|\bawait\b|\bclass\b/, "async/await/class"],
  [/\bassume\b|\baxiom\b/, "assume/axiom"],
  [/\bHostCheck_/, "reserved HostCheck_"],
];

const FORBIDDEN_DFY: Array<[RegExp, string]> = [
  [/\bassume\b/, "assume"],
  [/\baxiom\b/, "axiom"],
  [/:\s*verify\b/, "{:verify}"],
  [/:\s*extern\b/, "{:extern}"],
  [/\bdecreases\s*\*/, "decreases *"],
  [/\bexpect\b/, "expect"],
  [/\b(include|module|import)\b/, "include/module/import"],
  [/\bHostCheck_/, "reserved HostCheck_"],
];

const FORBIDDEN_SPEC_EXTRA: Array<[RegExp, string]> = [
  [/\b(PrevSpec|NextSpec)\b/, "PrevSpec/NextSpec reference inside specDfy"],
  [/\b(class|trait|method|newtype|abstract|refines|extends)\b/, "imperative/module construct in specDfy"],
];

function stripTsComments(src: string): string {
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
  if (/@"/.test(src)) return { ok: false, error: "Verbatim @\"...\" strings forbidden in candidate Dafny" };
  const clean = src
    .replace(/\/\*[\s\S]*?\*\//g, " ")
    .replace(/\/\/.*$/gm, "")
    .replace(/"(?:\\.|[^"\\])*"/g, "\"\"")
    .replace(/'(?:\\.|[^'\\])*'/g, "''");
  return { ok: true, clean };
}

function balancedBraces(clean: string): boolean {
  let depth = 0;
  for (const ch of clean) {
    if (ch === "{") depth++;
    else if (ch === "}" && --depth < 0) return false;
  }
  return depth === 0;
}

function auditSpecDfy(specDfy: string): GateResult {
  const s = stripDfy(specDfy);
  if (!s.ok) return { ok: false, error: s.error };
  if (!balancedBraces(s.clean)) return { ok: false, error: "Unbalanced braces in specDfy (module-escape guard)" };
  for (const [re, label] of [...FORBIDDEN_DFY, ...FORBIDDEN_SPEC_EXTRA]) {
    if (re.test(s.clean)) return { ok: false, error: `Forbidden Dafny construct in specDfy: ${label}` };
  }
  return { ok: true };
}

function auditProofDfy(proofDfy: string): GateResult {
  const s = stripDfy(proofDfy);
  if (!s.ok) return { ok: false, error: s.error };
  for (const [re, label] of FORBIDDEN_DFY) {
    if (re.test(s.clean)) return { ok: false, error: `Forbidden Dafny construct: ${label}` };
  }
  return { ok: true };
}

function wrapSpecModule(name: "PrevSpec" | "NextSpec", body: string): string {
  return `include "root.dfy"\n\nmodule ${name} {\n  import opened RootObligation\n\n${body.trim()}\n}\n`;
}

/**
 * Verify a candidate `(nextSpecDfy, sourceTs, proofDfy)` against active `prevSpecDfy`
 * and immutable `RootObligation` (`root.dfy` + `harness.dfy`) BEFORE any Worker boots.
 */
export function verifyAllocatorCandidate(
  input: { prevSpecDfy: string; nextSpecDfy: string; sourceTs: string; proofDfy: string },
  options: { timeoutMs?: number; verificationTimeLimitSec?: number } = {},
): GateResult & { stage?: string; durationMs: number } {
  const start = Date.now();
  const timeoutMs = options.timeoutMs ?? 60_000;
  const vLimit = options.verificationTimeLimitSec ?? 20;

  if (!input.sourceTs.includes("//@ backend dafny")) {
    return { ok: false, stage: "audit_ts", error: "Missing `//@ backend dafny`", durationMs: Date.now() - start };
  }
  const tsCode = stripTsComments(input.sourceTs);
  for (const [re, label] of FORBIDDEN_TS) {
    if (re.test(tsCode)) {
      return { ok: false, stage: "audit_ts", error: `Forbidden TS construct: ${label}`, durationMs: Date.now() - start };
    }
  }
  if (/^(export\s+)?(let|var)\s+/m.test(tsCode)) {
    return { ok: false, stage: "audit_ts", error: "Top-level mutable let/var forbidden", durationMs: Date.now() - start };
  }

  for (const [label, res] of [
    ["audit_spec", auditSpecDfy(input.prevSpecDfy)],
    ["audit_spec", auditSpecDfy(input.nextSpecDfy)],
    ["audit_dfy", auditProofDfy(input.proofDfy)],
  ] as const) {
    if (!res.ok) return { ok: false, stage: label, error: res.error, durationMs: Date.now() - start };
  }

  const dir = mkdtempSync(join(tmpdir(), "theseus-pcc-"));
  try {
    const tsPath = join(dir, "candidate.ts");
    const genPath = join(dir, "candidate.dfy.gen");
    const dfyPath = join(dir, "candidate.dfy");
    const harnessPath = join(dir, "harness.dfy");
    writeFileSync(tsPath, input.sourceTs, "utf8");

    const gen = spawnSync(process.execPath, [LSC, "gen", "--backend=dafny", tsPath], {
      cwd: dir,
      encoding: "utf8",
      timeout: timeoutMs,
    });
    if (gen.status !== 0) {
      return {
        ok: false,
        stage: "lsc_gen",
        error: `lsc gen failed:\n${`${gen.stdout ?? ""}\n${gen.stderr ?? ""}`.trim()}`,
        durationMs: Date.now() - start,
      };
    }

    const generated = readFileSync(genPath, "utf8");
    const fullDfy = `${generated.trimEnd()}\n\n// --- Candidate proof ---\n${input.proofDfy.trim()}\n`;
    writeFileSync(dfyPath, fullDfy, "utf8");

    const fullAudit = auditProofDfy(fullDfy);
    if (!fullAudit.ok) {
      return { ok: false, stage: "audit_dfy", error: fullAudit.error, durationMs: Date.now() - start };
    }

    const check = spawnSync(process.execPath, [LSC, "gen-check", "--backend=dafny", tsPath], {
      cwd: dir,
      encoding: "utf8",
      timeout: timeoutMs,
    });
    if (check.status !== 0) {
      return {
        ok: false,
        stage: "lsc_gen_check",
        error: `lsc gen-check failed:\n${`${check.stdout ?? ""}\n${check.stderr ?? ""}`.trim()}`,
        durationMs: Date.now() - start,
      };
    }

    copyFileSync(ROOT_DFY, join(dir, "root.dfy"));
    copyFileSync(HARNESS_DFY, harnessPath);
    writeFileSync(join(dir, "prev_spec.dfy"), wrapSpecModule("PrevSpec", input.prevSpecDfy), "utf8");
    writeFileSync(join(dir, "next_spec.dfy"), wrapSpecModule("NextSpec", input.nextSpecDfy), "utf8");

    const args = ["verify", "--verify-included-files", "--verification-time-limit", String(vLimit)];
    if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
    args.push(harnessPath);

    const dafny = spawnSync(resolveDafnyBin(), args, { cwd: dir, encoding: "utf8", timeout: timeoutMs });
    const out = `${dafny.stdout ?? ""}\n${dafny.stderr ?? ""}`.trim();
    if (dafny.error || dafny.status !== 0 || !/\b0 errors\b/.test(out)) {
      return {
        ok: false,
        stage: "dafny_verify",
        error: dafny.error ? dafny.error.message : out,
        durationMs: Date.now() - start,
      };
    }
    return { ok: true, durationMs: Date.now() - start };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** Read the active generation's verified specification metadata (`specName`, `specDfy`). */
export function getActiveSpecMeta(vessel: Vessel, genId = vessel.getActiveGenId()): {
  specName: string;
  specDfy: string;
} {
  const bp = vessel.getBlueprint(genId);
  const contrib = bp?.contributions.find(c => c.protocolId === "proto:allocator");
  const mod = contrib ? bp?.modules.find(m => m.id === contrib.moduleId) : undefined;
  return {
    specName: typeof mod?.meta?.specName === "string" ? mod.meta.specName : "P0:root",
    specDfy: typeof mod?.meta?.specDfy === "string" ? mod.meta.specDfy : ROOT_SPEC_DFY,
  };
}

/**
 * Host `preBootGate` for `proto:allocator` (zero edits to `src/`):
 *   - Enforces single pure `lang: "ts"` contributor bound to `exportName === "allocate"`,
 *   - Pins all non-allocator shell modules to Gen 0,
 *   - Verifies `NextSpec ==> PrevSpec`, `NextSpec ==> RootObligation`, and `allocate` satisfies
 *     `NextSpec` on all valid inputs BEFORE any Worker Thread boots.
 */
export function createAllocatorPreBootGate(
  options: { pinNonAllocatorModules?: boolean } = {},
): NonNullable<VesselOptions["preBootGate"]> {
  const pinShell = options.pinNonAllocatorModules ?? true;
  return async (vessel: Vessel, bp: Blueprint, meta): Promise<GateResult> => {
    const contribs = bp.contributions.filter(c => c.protocolId === "proto:allocator");
    if (contribs.length !== 1) {
      return { ok: false, error: `Expected exactly 1 proto:allocator contributor, got ${contribs.length}` };
    }
    if (contribs[0].exportName !== "allocate") {
      return {
        ok: false,
        error: `Allocator contribution must bind verified exportName "allocate", got "${contribs[0].exportName}"`,
      };
    }
    const allocModId = contribs[0].moduleId;
    const mod = bp.modules.find(m => m.id === allocModId);
    if (!mod || mod.lang !== "ts" || typeof mod.source !== "string") {
      return { ok: false, error: `Allocator module "${allocModId}" must provide inline lang: "ts" source` };
    }
    if (mod.caps.length > 0) {
      return { ok: false, error: `Allocator module must be pure (caps: []), got ${JSON.stringify(mod.caps)}` };
    }
    if (!meta.isBootstrap && pinShell) {
      const bp0 = vessel.getBlueprint(0);
      if (bp0) {
        const g0AllocIds = new Set(
          bp0.contributions.filter(c => c.protocolId === "proto:allocator").map(c => c.moduleId),
        );
        const strip = (m: Blueprint["modules"][number]) => ({
          id: m.id, caps: m.caps, source: m.source, filePath: m.filePath, lang: m.lang,
        });
        const expected = bp0.modules.filter(m => !g0AllocIds.has(m.id)).map(strip);
        const actual = bp.modules.filter(m => m.id !== allocModId).map(strip);
        if (JSON.stringify(actual) !== JSON.stringify(expected)) {
          return {
            ok: false,
            error: "Non-allocator modules are pinned to Gen 0; only the proto:allocator module may change",
          };
        }
      }
    }

    const nextSpecDfy = typeof mod.meta?.specDfy === "string" ? mod.meta.specDfy : ROOT_SPEC_DFY;
    const proofDfy = mod.meta?.proofDfy;
    if (typeof proofDfy !== "string" || proofDfy.trim().length === 0) {
      return { ok: false, error: `Allocator module "${mod.id}" missing meta.proofDfy` };
    }
    const prevSpecDfy = meta.isBootstrap ? ROOT_SPEC_DFY : getActiveSpecMeta(vessel).specDfy;
    const res = verifyAllocatorCandidate({ prevSpecDfy, nextSpecDfy, sourceTs: mod.source, proofDfy });
    return res.ok ? { ok: true } : { ok: false, error: `[${res.stage}] ${res.error}` };
  };
}

export interface FairnessProbe {
  name: string;
  requests: number[];
  budget: number;
  minPerRequester: number;
  minTotalAllocated: number;
}

export const FAIRNESS_PROBES: FairnessProbe[] = [
  { name: "equal-demand", requests: [10, 10, 10], budget: 12, minPerRequester: 3, minTotalAllocated: 10 },
  { name: "asymmetric", requests: [2, 10, 10], budget: 12, minPerRequester: 2, minTotalAllocated: 10 },
  { name: "tight-spread", requests: [5, 5, 5, 5], budget: 8, minPerRequester: 1, minTotalAllocated: 7 },
];

/** Host `shadowGate` enforcing empirical fairness & utilization inside the isolated shadow Worker. */
export function createAllocatorShadowGate(
  probes: FairnessProbe[] = FAIRNESS_PROBES,
): NonNullable<VesselOptions["shadowGate"]> {
  return async (vessel: Vessel, candidateGenId: number): Promise<GateResult> => {
    const [contrib] = vessel.resolve("proto:allocator", candidateGenId);
    if (!contrib) return { ok: false, error: "No proto:allocator contributor in shadow gen" };
    for (const p of probes) {
      const out = await vessel.invokeInGen<number[]>(
        candidateGenId,
        9,
        { moduleId: contrib.moduleId, exportName: contrib.exportName },
        { requests: p.requests, budget: p.budget },
      );
      if (!out.ok) return { ok: false, error: `Probe "${p.name}" crashed: ${out.error}` };
      const alloc = out.value;
      const sum = alloc.reduce((a, b) => a + b, 0);
      const min = alloc.length > 0 ? Math.min(...alloc) : 0;
      if (alloc.length !== p.requests.length || min < p.minPerRequester || sum < p.minTotalAllocated) {
        return {
          ok: false,
          error: `Probe "${p.name}" failed: got ${JSON.stringify(alloc)} (min=${min} < ${p.minPerRequester} or sum=${sum} < ${p.minTotalAllocated})`,
        };
      }
    }
    return { ok: true };
  };
}
