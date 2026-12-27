#!/usr/bin/env node
import { execFileSync, spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const LEMMASCRIPT_ROOT = process.env.LEMMASCRIPT_ROOT ?? resolve(ROOT, "../LemmaScript");
const LSC = process.env.LEMMASCRIPT_LSC ?? resolve(LEMMASCRIPT_ROOT, "tools/dist/lsc.js");
const TSC = resolve(LEMMASCRIPT_ROOT, "node_modules/typescript/bin/tsc");

function resolveDafnyBin() {
  if (process.env.DAFNY_BIN) return process.env.DAFNY_BIN;
  const r = spawnSync("/bin/sh", ["-c", "command -v dafny"], { encoding: "utf8" });
  return r.status === 0 && r.stdout.trim() ? r.stdout.trim() : "dafny";
}

function run(cmd, args) {
  console.log(`\n$ ${cmd} ${args.join(" ")}`);
  execFileSync(cmd, args, { cwd: ROOT, stdio: "inherit" });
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
    run("quint", ["typecheck", "specs/kernel.qnt"]);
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
  },
  core() {
    run("node", ["--test", "tests/essence.test.ts"]);
  },
  allocator() {
    run("node", ["--test", "tests/allocator.test.ts"]);
  },
};

const cmd = process.argv[2] ?? "all";
if (cmd === "all") {
  stages.typecheck();
  stages.dafny();
  stages.quint();
  stages.core();
  stages.allocator();
} else if (cmd in stages) {
  stages[cmd]();
} else {
  console.error(`Unknown stage "${cmd}". Valid: typecheck, dafny, quint, core, allocator, all`);
  process.exit(1);
}
