#!/usr/bin/env node
import { execFileSync } from "node:child_process";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = dirname(fileURLToPath(import.meta.url));
const ROOT = resolve(__dirname, "..");
const LSC = process.env.LEMMASCRIPT_LSC ?? resolve(ROOT, "../LemmaScript/tools/dist/lsc.js");
const TSC = resolve(ROOT, "../LemmaScript/node_modules/typescript/bin/tsc");
const LQ = process.env.LEMMASCRIPT_QUINT_CLI ?? resolve(ROOT, "../lemmascript-quint/dist/cli.js");

function run(cmd, args, opts = {}) {
  console.log(`\n$ ${cmd} ${args.join(" ")}`);
  execFileSync(cmd, args, { cwd: ROOT, stdio: "inherit", ...opts });
}

function runExpectFail(label, cmd, args) {
  console.log(`\n$ [expect-fail: ${label}] ${cmd} ${args.join(" ")}`);
  try {
    execFileSync(cmd, args, { cwd: ROOT, stdio: "pipe" });
  } catch {
    console.log(`  ✓ Negative control caught as expected (${label})`);
    return;
  }
  throw new Error(`Negative control unexpectedly passed: ${label}`);
}

const stages = {
  typecheck() {
    run("node", [TSC, "--noEmit"]);
  },

  dafny() {
    run("node", [LSC, "gen-check", "--backend=dafny", "src/kernel/keel.ts"]);
    run("node", [LSC, "gen-check", "--backend=dafny", "src/kernel/protocols.ts"]);
    run("/bin/sh", ["-c", "dafny verify proofs/src/kernel/keel.dfy"]);
    run("/bin/sh", ["-c", "dafny verify proofs/src/kernel/protocols.dfy"]);
  },

  quint() {
    run("node", [LQ, "check", "src/kernel/keel.ts", `--lsc=${LSC}`]);
    run("quint", ["typecheck", "specs/keel.qnt"]);
    run("quint", ["typecheck", "specs/keel_bug_no_rcu.qnt"]);
    run("quint", ["typecheck", "specs/keel_bug_escalation.qnt"]);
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
  },

  tlc() {
    run("node", [LQ, "verify", "specs/keel.qnt", "--main=keel", "--invariant=KeelSafety", "--verifier=tlc"]);
    runExpectFail("no-rcu-tlc", "node", [
      LQ,
      "verify",
      "specs/keel_bug_no_rcu.qnt",
      "--main=keel_bug_no_rcu",
      "--invariant=RcuPinningInv",
      "--verifier=tlc",
    ]);
    runExpectFail("escalation-tlc", "node", [
      LQ,
      "verify",
      "specs/keel_bug_escalation.qnt",
      "--main=keel_bug_escalation",
      "--invariant=CommittedSoundInv",
      "--verifier=tlc",
    ]);
  },

  mutate() {
    run("node", [
      LQ,
      "mutate",
      "src/kernel/keel.ts",
      "--spec=specs/keel.qnt",
      "--main=keel",
      "--invariant=KeelSafety",
      "--fn=canProposeCaps,canStageGeneration,canBeginShadow,canCommitGeneration,canTerminateGeneration",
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
    run("node", ["--test", "tests/vessel_e2e.spec.ts"]);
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
