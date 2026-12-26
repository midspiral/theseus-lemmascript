#!/usr/bin/env node
import { execFileSync, spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = dirname(fileURLToPath(import.meta.url));
const ROOT = resolve(__dirname, "..");
const LEMMASCRIPT_ROOT = process.env.LEMMASCRIPT_ROOT ?? resolve(ROOT, "../LemmaScript");
const LEMMASCRIPT_QUINT_ROOT = process.env.LEMMASCRIPT_QUINT_ROOT ?? resolve(ROOT, "../lemmascript-quint");
const LSC = process.env.LEMMASCRIPT_LSC ?? resolve(LEMMASCRIPT_ROOT, "tools/dist/lsc.js");
const TSC = resolve(LEMMASCRIPT_ROOT, "node_modules/typescript/bin/tsc");
const LQ = process.env.LEMMASCRIPT_QUINT_CLI ?? resolve(LEMMASCRIPT_QUINT_ROOT, "dist/cli.js");

function run(cmd, args, opts = {}) {
  console.log(`\n$ ${cmd} ${args.join(" ")}`);
  execFileSync(cmd, args, { cwd: ROOT, stdio: "inherit", ...opts });
}

function runExpectFail(label, cmd, args, { mode = "sim" } = {}) {
  console.log(`\n$ [expect-fail: ${label}] ${cmd} ${args.join(" ")}`);
  const res = spawnSync(cmd, args, { cwd: ROOT, encoding: "utf8" });
  if (res.error) {
    throw new Error(`Negative control (${label}) failed to spawn: ${res.error.message}`);
  }
  if (res.status === 0) {
    throw new Error(`Negative control unexpectedly passed: ${label}`);
  }
  const output = `${res.stdout ?? ""}\n${res.stderr ?? ""}`;
  const isViolation =
    mode === "tlc"
      ? /Error:\s*Invariant\s+\S+\s+is violated\./.test(output) &&
        /\[violation\]\s+Found an issue/i.test(output)
      : /error:\s*Invariant violated/i.test(output) ||
        /\[violation\]\s+Found an issue/i.test(output);
  if (!isViolation) {
    throw new Error(
      `Negative control (${label}) failed for a non-violation reason (exit=${res.status}):\n${output.trim()}`,
    );
  }
  console.log(`  ✓ Negative control caught invariant violation as expected (${label})`);
}

function assertAxiomFree(relPaths) {
  for (const rel of relPaths) {
    const text = readFileSync(resolve(ROOT, rel), "utf8");
    const lines = text.split("\n");
    for (let i = 0; i < lines.length; i++) {
      const code = lines[i].replace(/\/\/.*$/, "");
      if (/\b(assume|axiom)\b/.test(code)) {
        throw new Error(`Forbidden assume/axiom found in ${rel}:${i + 1}: ${lines[i].trim()}`);
      }
    }
  }
  console.log(`  ✓ Axiom/assume check passed (${relPaths.join(", ")})`);
}

const stages = {
  typecheck() {
    run("node", [TSC, "--noEmit"]);
  },

  dafny() {
    run("node", [LSC, "gen-check", "--backend=dafny", "src/kernel/keel.ts"]);
    run("node", [LSC, "gen-check", "--backend=dafny", "src/kernel/protocols.ts"]);
    assertAxiomFree(["proofs/src/kernel/keel.dfy", "proofs/src/kernel/protocols.dfy"]);
    const solverArg = process.env.DAFNY_SOLVER_PATH ? ` --solver-path "${process.env.DAFNY_SOLVER_PATH}"` : "";
    run("/bin/sh", ["-c", `dafny verify${solverArg} proofs/src/kernel/keel.dfy`]);
    run("/bin/sh", ["-c", `dafny verify${solverArg} proofs/src/kernel/protocols.dfy`]);
  },

  quint() {
    run("node", [LQ, "check", "src/kernel/keel.ts", `--lsc=${LSC}`]);
    run("quint", ["typecheck", "specs/keel.qnt"]);
    run("quint", ["typecheck", "specs/effects.qnt"]);
    run("quint", ["typecheck", "specs/keel_bug_no_rcu.qnt"]);
    run("quint", ["typecheck", "specs/keel_bug_escalation.qnt"]);
    run("quint", ["typecheck", "specs/keel_bug_async_reclaim.qnt"]);
    run("quint", ["typecheck", "specs/keel_bug_session_race.qnt"]);
    run("quint", ["typecheck", "specs/keel_bug_stale_proposal.qnt"]);
    run("quint", ["typecheck", "specs/keel_bug_aborted_commit.qnt"]);
    run("quint", ["typecheck", "specs/effects_bug_race_orphan.qnt"]);
    run("quint", ["typecheck", "specs/effects_bug_shadow_leak.qnt"]);
    run("quint", [
      "run",
      "specs/keel.qnt",
      "--backend=typescript",
      "--main=keel",
      "--invariant=KeelSafety",
      "--max-samples=300",
      "--max-steps=30",
      "--verbosity=1",
    ]);
    run("quint", [
      "run",
      "specs/effects.qnt",
      "--backend=typescript",
      "--main=effects",
      "--invariant=EffectsSafety",
      "--max-samples=300",
      "--max-steps=30",
      "--verbosity=1",
    ]);
    runExpectFail("no-rcu-sim", "quint", [
      "run",
      "specs/keel_bug_no_rcu.qnt",
      "--backend=typescript",
      "--main=keel_bug_no_rcu",
      "--invariant=RcuPinningInv",
      "--max-samples=200",
      "--max-steps=20",
      "--verbosity=0",
    ]);
    runExpectFail("escalation-sim", "quint", [
      "run",
      "specs/keel_bug_escalation.qnt",
      "--backend=typescript",
      "--main=keel_bug_escalation",
      "--invariant=CommittedSoundInv",
      "--max-samples=200",
      "--max-steps=20",
      "--verbosity=0",
    ]);
    runExpectFail("async-reclaim-sim", "quint", [
      "run",
      "specs/keel_bug_async_reclaim.qnt",
      "--backend=typescript",
      "--main=keel_bug_async_reclaim",
      "--invariant=UnbrickableRollbackInv",
      "--max-samples=300",
      "--max-steps=25",
      "--verbosity=0",
    ]);
    runExpectFail("session-race-sim", "quint", [
      "run",
      "specs/keel_bug_session_race.qnt",
      "--backend=typescript",
      "--main=keel_bug_session_race",
      "--invariant=SessionExclusionInv",
      "--max-samples=200",
      "--max-steps=15",
      "--verbosity=0",
    ]);
    runExpectFail("stale-proposal-sim", "quint", [
      "run",
      "specs/keel_bug_stale_proposal.qnt",
      "--backend=typescript",
      "--main=keel_bug_stale_proposal",
      "--invariant=SwapCandidateInv",
      "--max-samples=200",
      "--max-steps=15",
      "--verbosity=0",
    ]);
    runExpectFail("aborted-commit-sim", "quint", [
      "run",
      "specs/keel_bug_aborted_commit.qnt",
      "--backend=typescript",
      "--main=keel_bug_aborted_commit",
      "--invariant=OriginAuthorizedCommitInv",
      "--max-samples=300",
      "--max-steps=25",
      "--verbosity=0",
    ]);
    runExpectFail("race-orphan-sim", "quint", [
      "run",
      "specs/effects_bug_race_orphan.qnt",
      "--backend=typescript",
      "--main=effects_bug_race_orphan",
      "--invariant=NoUnauthorizedLiveEffectInv",
      "--max-samples=200",
      "--max-steps=15",
      "--verbosity=0",
    ]);
    runExpectFail("shadow-leak-sim", "quint", [
      "run",
      "specs/effects_bug_shadow_leak.qnt",
      "--backend=typescript",
      "--main=effects_bug_shadow_leak",
      "--invariant=NoUnauthorizedLiveEffectInv",
      "--max-samples=200",
      "--max-steps=15",
      "--verbosity=0",
    ]);
  },

  tlc() {
    run("node", [LQ, "verify", "specs/keel.qnt", "--main=keel", "--invariant=KeelSafety", "--verifier=tlc"]);
    run("node", [LQ, "verify", "specs/effects.qnt", "--main=effects", "--invariant=EffectsSafety", "--verifier=tlc"]);
    runExpectFail("no-rcu-tlc", "node", [
      LQ,
      "verify",
      "specs/keel_bug_no_rcu.qnt",
      "--main=keel_bug_no_rcu",
      "--invariant=RcuPinningInv",
      "--verifier=tlc",
    ], { mode: "tlc" });
    runExpectFail("escalation-tlc", "node", [
      LQ,
      "verify",
      "specs/keel_bug_escalation.qnt",
      "--main=keel_bug_escalation",
      "--invariant=CommittedSoundInv",
      "--verifier=tlc",
    ], { mode: "tlc" });
    runExpectFail("async-reclaim-tlc", "node", [
      LQ,
      "verify",
      "specs/keel_bug_async_reclaim.qnt",
      "--main=keel_bug_async_reclaim",
      "--invariant=UnbrickableRollbackInv",
      "--verifier=tlc",
    ], { mode: "tlc" });
    runExpectFail("session-race-tlc", "node", [
      LQ,
      "verify",
      "specs/keel_bug_session_race.qnt",
      "--main=keel_bug_session_race",
      "--invariant=SessionExclusionInv",
      "--verifier=tlc",
    ], { mode: "tlc" });
    runExpectFail("stale-proposal-tlc", "node", [
      LQ,
      "verify",
      "specs/keel_bug_stale_proposal.qnt",
      "--main=keel_bug_stale_proposal",
      "--invariant=SwapCandidateInv",
      "--verifier=tlc",
    ], { mode: "tlc" });
    runExpectFail("aborted-commit-tlc", "node", [
      LQ,
      "verify",
      "specs/keel_bug_aborted_commit.qnt",
      "--main=keel_bug_aborted_commit",
      "--invariant=OriginAuthorizedCommitInv",
      "--verifier=tlc",
    ], { mode: "tlc" });
    runExpectFail("race-orphan-tlc", "node", [
      LQ,
      "verify",
      "specs/effects_bug_race_orphan.qnt",
      "--main=effects_bug_race_orphan",
      "--invariant=NoUnauthorizedLiveEffectInv",
      "--verifier=tlc",
    ], { mode: "tlc" });
    runExpectFail("shadow-leak-tlc", "node", [
      LQ,
      "verify",
      "specs/effects_bug_shadow_leak.qnt",
      "--main=effects_bug_shadow_leak",
      "--invariant=NoUnauthorizedLiveEffectInv",
      "--verifier=tlc",
    ], { mode: "tlc" });
  },

  mutate() {
    run("node", [
      LQ,
      "mutate",
      "src/kernel/keel.ts",
      "--spec=specs/keel.qnt",
      "--main=keel",
      "--invariant=KeelSafety",
      "--fn=canProposeCaps,canStageGeneration,canBeginShadow,canCommitGeneration,canUseAsRollbackAnchor,canStartStep,canBeginTerminateGeneration,canCompleteTerminateGeneration",
      "--mode=simulate",
      "--max-samples=300",
      "--max-steps=30",
      "--seed=0x735e",
      `--lsc=${LSC}`,
    ]);
    run("node", [
      LQ,
      "mutate",
      "src/kernel/keel.ts",
      "--spec=specs/effects.qnt",
      "--main=effects",
      "--invariant=EffectsSafety",
      "--fn=canSpawnChildInvocation,canApplyLiveEffect,canStageGeneration,canCommitGeneration",
      "--mode=simulate",
      "--max-samples=300",
      "--max-steps=30",
      "--seed=0x735e",
      `--lsc=${LSC}`,
    ]);
  },

  mbt() {
    run("node", ["--test", "tests/keel_mbt.spec.ts"]);
  },

  e2e() {
    run("node", ["--test", "tests/vessel_e2e.spec.ts", "tests/theseus-c87fd6d.test.mjs"]);
  },

  demo() {
    run("node", ["demo/run-demo.ts"]);
  },
};

const cmd = process.argv[2] ?? "all";
if (cmd === "all") {
  stages.typecheck();
  stages.dafny();
  stages.quint();
  stages.mbt();
  stages.e2e();
  stages.demo();
} else if (cmd in stages) {
  stages[cmd]();
} else {
  console.error(`Unknown stage "${cmd}". Valid stages: ${Object.keys(stages).join(", ")}, all`);
  process.exit(1);
}
