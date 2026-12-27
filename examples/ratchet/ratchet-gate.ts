import { spawnSync } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import type { Blueprint, GateResult, VesselOptions } from "../../src/types.ts";
import type { Vessel } from "../../src/vessel.ts";
import { FAIRNESS_PROBES, type FairnessProbe } from "../allocator/proof-gate.ts";
import { ROOT_SPEC_DFY } from "./specs.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(__dirname, "../..");
const LEMMASCRIPT_ROOT = process.env.LEMMASCRIPT_ROOT ?? resolve(REPO_ROOT, "../LemmaScript");
const LSC = process.env.LEMMASCRIPT_LSC ?? resolve(LEMMASCRIPT_ROOT, "tools/dist/lsc.js");
const ROOT_DFY = resolve(__dirname, "root.dfy");
const HARNESS_DFY = resolve(__dirname, "harness.dfy");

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

const FORBIDDEN_COMMON_DFY: Array<[RegExp, string]> = [
  [/\bassume\b/, "assume"],
  [/\baxiom\b/, "axiom"],
  [/:\s*verify\b/, "{:verify}"],
  [/:\s*extern\b/, "{:extern}"],
  [/\bdecreases\s*\*/, "decreases *"],
  [/\bexpect\b/, "expect"],
  [/\binclude\b/, "include"],
  [/\bmodule\b/, "module"],
  [/\bimport\b/, "import"],
  [/\bHostCheck_/, "reserved HostCheck_"],
];

const FORBIDDEN_SPEC_EXTRA: Array<[RegExp, string]> = [
  [/\bPrevSpec\b/, "PrevSpec reference inside specDfy (specs must be self-contained over RootObligation)"],
  [/\bNextSpec\b/, "NextSpec reference inside specDfy"],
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

function stripDfyCommentsAndStrings(src: string): { ok: true; clean: string } | { ok: false; error: string } {
  if (/@"/.test(src)) {
    return { ok: false, error: "Verbatim @\"...\" strings are forbidden in candidate Dafny" };
  }
  const noComments = src.replace(/\/\*[\s\S]*?\*\//g, " ").replace(/\/\/.*$/gm, "");
  const clean = noComments
    .replace(/"(?:\\.|[^"\\])*"/g, "\"\"")
    .replace(/'(?:\\.|[^'\\])*'/g, "''");
  return { ok: true, clean };
}

function checkBalancedBraces(clean: string): boolean {
  let depth = 0;
  for (let i = 0; i < clean.length; i++) {
    const ch = clean[i];
    if (ch === "{") depth++;
    else if (ch === "}") {
      depth--;
      if (depth < 0) return false;
    }
  }
  return depth === 0;
}

export function auditSpecDfy(specDfy: string): GateResult {
  const stripped = stripDfyCommentsAndStrings(specDfy);
  if (!stripped.ok) return { ok: false, error: stripped.error };
  if (!checkBalancedBraces(stripped.clean)) {
    return { ok: false, error: "Unbalanced braces in specDfy (module-escape guard)" };
  }
  for (const [re, label] of [...FORBIDDEN_COMMON_DFY, ...FORBIDDEN_SPEC_EXTRA]) {
    if (re.test(stripped.clean)) {
      return { ok: false, error: `Forbidden Dafny construct in specDfy: ${label}` };
    }
  }
  return { ok: true };
}

function auditProofDfy(proofDfy: string): GateResult {
  const stripped = stripDfyCommentsAndStrings(proofDfy);
  if (!stripped.ok) return { ok: false, error: stripped.error };
  for (const [re, label] of FORBIDDEN_COMMON_DFY) {
    if (re.test(stripped.clean)) {
      return { ok: false, error: `Forbidden Dafny construct in proofDfy: ${label}` };
    }
  }
  return { ok: true };
}

function wrapSpecModule(moduleName: "PrevSpec" | "NextSpec", specBody: string): string {
  return `include "root.dfy"\n\nmodule ${moduleName} {\n  import opened RootObligation\n\n${specBody.trim()}\n}\n`;
}

export interface RatchetVerifyInput {
  prevSpecDfy: string;
  nextSpecDfy: string;
  sourceTs: string;
  proofDfy: string;
}

/**
 * Verify a proof-carrying specification ratchet BEFORE spawning any Worker:
 *   1. `nextSpecDfy` strengthens `prevSpecDfy` (and immutable `RootObligation`),
 *   2. `sourceTs` (translated via `lsc gen` + `lsc gen-check`) satisfies `nextSpecDfy`
 *      on ALL valid inputs (constructive realizability — rules out vacuous specs like `false`).
 */
export function verifyRatchetCandidate(
  input: RatchetVerifyInput,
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

  const prevAudit = auditSpecDfy(input.prevSpecDfy);
  if (!prevAudit.ok) {
    return { ok: false, stage: "audit_spec", error: `prevSpecDfy: ${prevAudit.error}`, durationMs: Date.now() - start };
  }
  const nextAudit = auditSpecDfy(input.nextSpecDfy);
  if (!nextAudit.ok) {
    return { ok: false, stage: "audit_spec", error: nextAudit.error, durationMs: Date.now() - start };
  }
  const proofAudit = auditProofDfy(input.proofDfy);
  if (!proofAudit.ok) {
    return { ok: false, stage: "audit_dfy", error: proofAudit.error, durationMs: Date.now() - start };
  }

  const dir = mkdtempSync(join(tmpdir(), "theseus-ratchet-"));
  try {
    const tsPath = join(dir, "candidate.ts");
    const genPath = join(dir, "candidate.dfy.gen");
    const dfyPath = join(dir, "candidate.dfy");
    const rootPath = join(dir, "root.dfy");
    const prevPath = join(dir, "prev_spec.dfy");
    const nextPath = join(dir, "next_spec.dfy");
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
    const fullDfy = `${generated.trimEnd()}\n\n// --- Candidate ratchet proof ---\n${input.proofDfy.trim()}\n`;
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

    copyFileSync(ROOT_DFY, rootPath);
    copyFileSync(HARNESS_DFY, harnessPath);
    writeFileSync(prevPath, wrapSpecModule("PrevSpec", input.prevSpecDfy), "utf8");
    writeFileSync(nextPath, wrapSpecModule("NextSpec", input.nextSpecDfy), "utf8");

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

/** Extract the active generation's verified `specDfy` (or `ROOT_SPEC_DFY` if none). */
export function getActiveSpecMeta(vessel: Vessel, genId = vessel.getActiveGenId()): {
  specName: string;
  specDfy: string;
} {
  const bp = vessel.getBlueprint(genId);
  if (!bp) return { specName: "P0:root", specDfy: ROOT_SPEC_DFY };
  const contrib = bp.contributions.find(c => c.protocolId === "proto:allocator");
  const mod = contrib ? bp.modules.find(m => m.id === contrib.moduleId) : undefined;
  const specDfy = typeof mod?.meta?.specDfy === "string" ? mod.meta.specDfy : ROOT_SPEC_DFY;
  const specName = typeof mod?.meta?.specName === "string" ? mod.meta.specName : "P0:root";
  return { specName, specDfy };
}

/**
 * Host `preBootGate` implementing monotone specification ratcheting purely as a Theseus application:
 *   - Reads `PrevSpec` from the currently active generation's immutable blueprint (`ROOT_SPEC_DFY` at Gen 0),
 *   - Verifies `NextSpec ==> PrevSpec`, `NextSpec ==> RootObligation`, and `allocate` satisfies `NextSpec`
 *     BEFORE any candidate Worker Thread is booted,
 *   - Pins `exportName === "allocate"` and pins all non-allocator shell modules to Gen 0.
 */
export function createRatchetPreBootGate(
  options: { pinNonAllocatorModules?: boolean } = {},
): NonNullable<VesselOptions["preBootGate"]> {
  const pinNonAllocator = options.pinNonAllocatorModules ?? true;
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
    if (!meta.isBootstrap && pinNonAllocator) {
      const bp0 = vessel.getBlueprint(0);
      if (bp0) {
        const g0AllocIds = new Set(
          bp0.contributions.filter(c => c.protocolId === "proto:allocator").map(c => c.moduleId),
        );
        const expectedShell = bp0.modules
          .filter(m => !g0AllocIds.has(m.id))
          .map(m => ({ id: m.id, caps: m.caps, source: m.source, filePath: m.filePath, lang: m.lang }));
        const actualShell = bp.modules
          .filter(m => m.id !== allocModId)
          .map(m => ({ id: m.id, caps: m.caps, source: m.source, filePath: m.filePath, lang: m.lang }));
        if (JSON.stringify(actualShell) !== JSON.stringify(expectedShell)) {
          return {
            ok: false,
            error: "Non-allocator modules are pinned to Gen 0; only the proto:allocator module may change",
          };
        }
      }
    }

    const nextSpecDfy = mod.meta?.specDfy;
    const proofDfy = mod.meta?.proofDfy;
    if (typeof nextSpecDfy !== "string" || nextSpecDfy.trim().length === 0) {
      return { ok: false, error: `Allocator module "${mod.id}" missing meta.specDfy` };
    }
    if (typeof proofDfy !== "string" || proofDfy.trim().length === 0) {
      return { ok: false, error: `Allocator module "${mod.id}" missing meta.proofDfy` };
    }

    const prevSpecDfy = meta.isBootstrap ? ROOT_SPEC_DFY : getActiveSpecMeta(vessel).specDfy;
    const res = verifyRatchetCandidate({
      prevSpecDfy,
      nextSpecDfy,
      sourceTs: mod.source,
      proofDfy,
    });
    return res.ok ? { ok: true } : { ok: false, error: `[${res.stage}] ${res.error}` };
  };
}

/** Host `shadowGate` enforcing empirical fairness probes inside the isolated shadow Worker. */
export function createRatchetShadowGate(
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
