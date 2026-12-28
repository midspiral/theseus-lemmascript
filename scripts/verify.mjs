#!/usr/bin/env node
import { execFileSync, spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const LEMMASCRIPT_ROOT = process.env.LEMMASCRIPT_ROOT ?? resolve(ROOT, "../LemmaScript");
const LEMMASCRIPT_QUINT_ROOT = process.env.LEMMASCRIPT_QUINT_ROOT ?? resolve(ROOT, "../lemmascript-quint");
const LSC = process.env.LEMMASCRIPT_LSC ?? resolve(LEMMASCRIPT_ROOT, "tools/dist/lsc.js");
const TSC = resolve(LEMMASCRIPT_ROOT, "node_modules/typescript/bin/tsc");
const LQ = process.env.LEMMASCRIPT_QUINT_CLI ?? resolve(LEMMASCRIPT_QUINT_ROOT, "dist/cli.js");

function resolveDafnyBin() {
  if (process.env.DAFNY_BIN) return process.env.DAFNY_BIN;
  const r = spawnSync("/bin/sh", ["-c", "command -v dafny"], { encoding: "utf8" });
  return r.status === 0 && r.stdout.trim() ? r.stdout.trim() : "dafny";
}

function run(cmd, args) {
  console.log(`\n$ ${cmd} ${args.join(" ")}`);
  execFileSync(cmd, args, { cwd: ROOT, stdio: "inherit" });
}

function runExpectViolation(label, cmd, args, { mode = "sim" } = {}) {
  console.log(`\n$ [expect-violation: ${label}] ${cmd} ${args.join(" ")}`);
  const res = spawnSync(cmd, args, { cwd: ROOT, encoding: "utf8" });
  if (res.error) throw new Error(`Negative control (${label}) failed to spawn: ${res.error.message}`);
  if (res.status === 0) throw new Error(`Negative control unexpectedly passed: ${label}`);
  const out = `${res.stdout ?? ""}\n${res.stderr ?? ""}`;
  const isViolation =
    mode === "tlc"
      ? /Error:\s*Invariant\s+\S+\s+is violated\./.test(out) && /\[violation\]\s+Found an issue/i.test(out)
      : /error:\s*Invariant violated/i.test(out) || /\[violation\]\s+Found an issue/i.test(out);
  if (!isViolation) {
    throw new Error(`Negative control (${label}) failed without invariant violation:\n${out.trim()}`);
  }
  console.log(`  ✓ Negative control caught invariant violation (${label})`);
}

function assertAxiomFree(relPath) {
  const lines = readFileSync(resolve(ROOT, relPath), "utf8").split("\n");
  for (let i = 0; i < lines.length; i++) {
    const code = lines[i].replace(/\/\/.*$/, "");
    if (/\b(assume|axiom)\b/.test(code)) {
      throw new Error(`Forbidden assume/axiom in ${relPath}:${i + 1}: ${lines[i].trim()}`);
    }
  }
  console.log(`  ✓ Axiom-free check passed (${relPath})`);
}

const stages = {
  typecheck() {
    run("node", [TSC, "--noEmit"]);
  },

  dafny() {
    run("node", [LSC, "gen-check", "--backend=dafny", "src/kernel.ts"]);
    assertAxiomFree("proofs/src/kernel.dfy");
    const args = ["verify"];
    if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
    args.push("proofs/src/kernel.dfy");
    run(resolveDafnyBin(), args);
  },

  quint() {
    run("node", [LQ, "check", "src/kernel.ts", `--lsc=${LSC}`]);
    for (const spec of [
      "specs/kernel.qnt",
      "specs/bug_aborted_commit.qnt",
      "specs/bug_skip_preboot.qnt",
      "specs/bug_no_rcu.qnt",
    ]) {
      run("quint", ["typecheck", spec]);
    }
    run("quint", [
      "run",
      "specs/kernel.qnt",
      "--backend=typescript",
      "--main=kernel",
      "--invariant=Safety",
      "--max-samples=400",
      "--max-steps=30",
      "--verbosity=1",
    ]);
    runExpectViolation("aborted-commit-sim", "quint", [
      "run",
      "specs/bug_aborted_commit.qnt",
      "--backend=typescript",
      "--main=bug_aborted_commit",
      "--invariant=OriginAuthorizedCommitInv",
      "--max-samples=2000",
      "--max-steps=40",
      "--seed=0x735e",
      "--verbosity=0",
    ]);
    runExpectViolation("skip-preboot-sim", "quint", [
      "run",
      "specs/bug_skip_preboot.qnt",
      "--backend=typescript",
      "--main=bug_skip_preboot",
      "--invariant=TwoGateAdmissionInv",
      "--max-samples=500",
      "--max-steps=20",
      "--seed=0x735e",
      "--verbosity=0",
    ]);
    runExpectViolation("no-rcu-sim", "quint", [
      "run",
      "specs/bug_no_rcu.qnt",
      "--backend=typescript",
      "--main=bug_no_rcu",
      "--invariant=RcuPinningInv",
      "--max-samples=2000",
      "--max-steps=40",
      "--seed=0x735e",
      "--verbosity=0",
    ]);
  },

  tlc() {
    run("node", [LQ, "verify", "specs/kernel.qnt", "--main=kernel", "--invariant=Safety", "--verifier=tlc"]);
    runExpectViolation(
      "aborted-commit-tlc",
      "node",
      [LQ, "verify", "specs/bug_aborted_commit.qnt", "--main=bug_aborted_commit", "--invariant=OriginAuthorizedCommitInv", "--verifier=tlc"],
      { mode: "tlc" },
    );
    runExpectViolation(
      "skip-preboot-tlc",
      "node",
      [LQ, "verify", "specs/bug_skip_preboot.qnt", "--main=bug_skip_preboot", "--invariant=TwoGateAdmissionInv", "--verifier=tlc"],
      { mode: "tlc" },
    );
    runExpectViolation(
      "no-rcu-tlc",
      "node",
      [LQ, "verify", "specs/bug_no_rcu.qnt", "--main=bug_no_rcu", "--invariant=RcuPinningInv", "--verifier=tlc"],
      { mode: "tlc" },
    );
  },

  mutate() {
    run("node", [
      LQ,
      "mutate",
      "src/kernel.ts",
      "--spec=specs/kernel.qnt",
      "--main=kernel",
      "--invariant=Safety",
      "--fn=canStage,canBeginShadow,canCommit,canUseRollbackAnchor,canStartStep,canBeginReclaim,canFinishReclaim,canApplyLiveEffect",
      "--mode=simulate",
      "--max-samples=400",
      "--max-steps=30",
      "--seed=0x735e",
      `--lsc=${LSC}`,
    ]);
  },

  mbt() {
    run("node", ["--test", "tests/kernel_mbt.test.ts"]);
  },

  core() {
    run("node", ["--test", "tests/core.test.ts"]);
  },

  allocator() {
    run("node", ["--test", "tests/allocator.test.ts"]);
  },

  noninterference() {
    run("node", ["--test", "tests/noninterference.test.ts"]);
  },

  "reflective-ni"() {
    run("node", ["--test", "tests/reflective_noninterference.test.ts"]);
  },

  "open-reflection"() {
    run("node", ["--test", "tests/open_reflection.test.ts"]);
  },

  observational() {
    run("node", ["--test", "tests/observational.test.ts"]);
  },
};

const cmd = process.argv[2] ?? "all";
if (cmd === "all") {
  stages.typecheck();
  stages.dafny();
  stages.quint();
  stages.mbt();
  stages.core();
  stages.allocator();
  stages.noninterference();
  stages["reflective-ni"]();
  stages["open-reflection"]();
  stages.observational();
} else if (cmd in stages) {
  stages[cmd]();
} else {
  console.error(`Unknown stage "${cmd}". Valid: typecheck, dafny, quint, tlc, mutate, mbt, core, allocator, noninterference, reflective-ni, open-reflection, observational, all`);
  process.exit(1);
}
