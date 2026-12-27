import { spawnSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { Vessel } from "../../src/vessel.ts";
import type { Blueprint, EvolutionOutcome, GateResult, VesselOptions } from "../../src/types.ts";
import { EQUAL_SHARE_V3, GEN0_GREEDY, type AllocatorCandidate } from "../../examples/allocator/candidates.ts";
import { buildAllocatorBlueprint } from "../../examples/allocator/demo.ts";
import {
  createAllocatorPreBootGate,
  createAllocatorShadowGate,
  FAIRNESS_PROBES,
  getActiveSpecMeta,
  ROOT_SPEC_DFY,
} from "../../examples/allocator/proof-gate.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(__dirname, "../..");
const ALLOCATOR_DIR = resolve(REPO_ROOT, "examples/allocator");
const ROOT_DFY_PATH = resolve(ALLOCATOR_DIR, "root.dfy");
const HARNESS_DFY_PATH = resolve(ALLOCATOR_DIR, "harness.dfy");
const RUNS_DIR = resolve(__dirname, "runs");

const ENV_PATH = resolve(REPO_ROOT, ".env");
if (existsSync(ENV_PATH) && typeof process.loadEnvFile === "function") {
  process.loadEnvFile(ENV_PATH);
}

const MAX_TURNS = Number(process.env.PCC_MAX_TURNS ?? 12);
const REQUEST_TIMEOUT_MS = Number(process.env.PCC_REQUEST_TIMEOUT_MS ?? 180_000);

function resolveDafnyBin(): string {
  if (process.env.DAFNY_BIN) return process.env.DAFNY_BIN;
  const r = spawnSync("/bin/sh", ["-c", "command -v dafny"], { encoding: "utf8" });
  return r.status === 0 && r.stdout.trim() ? r.stdout.trim() : "dafny";
}

interface FailureCase {
  requests: number[];
  budget: number;
  badAlloc: number[];
}

/**
 * Domain-general failure-exclusion check (zero spec hints):
 * Uses Dafny to test whether `NextSpec.Pointwise(requests, budget, badAlloc)` is provably FALSE,
 * proving the candidate's newly formulated spec actually excludes the concrete bad behavior.
 */
export function verifySpecExcludesCase(
  specDfy: string,
  requests: number[],
  budget: number,
  badAlloc: number[],
  options: { timeoutMs?: number; verificationTimeLimitSec?: number } = {},
): { excludes: boolean; output: string; durationMs: number } {
  const start = Date.now();
  const dir = mkdtempSync(join(tmpdir(), "theseus-exclude-"));
  try {
    copyFileSync(ROOT_DFY_PATH, join(dir, "root.dfy"));
    writeFileSync(
      join(dir, "next_spec.dfy"),
      `include "root.dfy"\n\nmodule NextSpec {\n  import opened RootObligation\n\n${specDfy.trim()}\n}\n`,
      "utf8",
    );
    const fuel = Math.max(requests.length, badAlloc.length) + 4;
    const checkDfy = [
      `include "root.dfy"`,
      `include "next_spec.dfy"`,
      ``,
      `lemma {:fuel RootObligation.Sum, ${fuel}} CheckExcludesFailure()`,
      `  ensures !NextSpec.Pointwise([${requests.join(", ")}], ${budget}, [${badAlloc.join(", ")}])`,
      `{}`,
      ``,
    ].join("\n");
    const checkPath = join(dir, "check_exclude.dfy");
    writeFileSync(checkPath, checkDfy, "utf8");

    const args = [
      "verify",
      "--verification-time-limit",
      String(options.verificationTimeLimitSec ?? 15),
    ];
    if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
    args.push(checkPath);

    const res = spawnSync(resolveDafnyBin(), args, {
      cwd: dir,
      encoding: "utf8",
      timeout: options.timeoutMs ?? 30_000,
    });
    const output = `${res.stdout ?? ""}\n${res.stderr ?? ""}`.trim();
    const excludes = !res.error && res.status === 0 && /\b0 errors\b/.test(output);
    return { excludes, output, durationMs: Date.now() - start };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/**
 * Wrap the standard `createAllocatorPreBootGate()` with ONLY the observed-failure exclusion check
 * once discovery begins (requiring the agent to genuinely strengthen its active spec to exclude
 * the live observed defect — without prescribing any specific formula).
 */
function createDiscoveryPreBootGate(getTargetFailure: () => FailureCase | null): NonNullable<VesselOptions["preBootGate"]> {
  const baseGate = createAllocatorPreBootGate();
  return async (vessel: Vessel, bp: Blueprint, meta): Promise<GateResult> => {
    const base = await baseGate(vessel, bp, meta);
    if (!base.ok) return base;
    const target = getTargetFailure();
    if (!meta.isBootstrap && target) {
      const contrib = bp.contributions.find(c => c.protocolId === "proto:allocator");
      const mod = contrib ? bp.modules.find(m => m.id === contrib.moduleId) : undefined;
      const specDfy = typeof mod?.meta?.specDfy === "string" ? mod.meta.specDfy : ROOT_SPEC_DFY;
      const chk = verifySpecExcludesCase(specDfy, target.requests, target.budget, target.badAlloc);
      if (!chk.excludes) {
        return {
          ok: false,
          error:
            `[failure_exclusion] Your proposed specDfy still admits the observed failing output ` +
            `(${JSON.stringify(target.requests)}, budget=${target.budget} -> ${JSON.stringify(target.badAlloc)}). ` +
            `Strengthen NextSpec.Pointwise to formally rule out this failure class.`,
        };
      }
    }
    return { ok: true };
  };
}

// --- OpenAI /v1/responses API Client (tool calling with reasoning enabled) ---

const TOOLS = [
  {
    type: "function",
    name: "inspect_system",
    description:
      "Inspect the currently active allocator generation: genId, specName, specDfy, sourceTs, proofDfy, and the host's immutable root.dfy and harness.dfy.",
    parameters: { type: "object", properties: {}, additionalProperties: false },
  },
  {
    type: "function",
    name: "run_allocation",
    description: "Run the currently active live `proto:allocator` inside the Node Worker on a concrete (requests, budget) input.",
    parameters: {
      type: "object",
      properties: {
        requests: { type: "array", items: { type: "integer" } },
        budget: { type: "integer" },
      },
      required: ["requests", "budget"],
      additionalProperties: false,
    },
  },
  {
    type: "function",
    name: "propose_ratchet",
    description:
      "Propose a strengthened specification (`specName`, `specDfy`) together with a pure LemmaScript TypeScript implementation (`sourceTs`) and Dafny proof (`proofDfy`) through Theseus's live `cap.call('evolve', ...)`.",
    parameters: {
      type: "object",
      properties: {
        name: { type: "string", description: "Short module id (e.g. alloc-refined)." },
        specName: { type: "string", description: "Short name for the tightened specification (e.g. P2:...)." },
        specDfy: {
          type: "string",
          description:
            "Self-contained Dafny body for `module NextSpec { import opened RootObligation ... }` defining `predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)` and `predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>)`. No `module`/`import`/`include`/`assume`/`axiom`/`PrevSpec`/`NextSpec`.",
        },
        sourceTs: {
          type: "string",
          description:
            "Pure LemmaScript TypeScript starting with `//@ backend dafny` and exporting `AllocationInput` and `allocate(input: AllocationInput): number[]`.",
        },
        proofDfy: {
          type: "string",
          description:
            "Zero-axiom Dafny proof discharging `ProveSatisfiesNext_Pointwise(requests, budget)` and `ProveSatisfiesNext_Relational(requests, b1, b2)`.",
        },
      },
      required: ["name", "specName", "specDfy", "sourceTs", "proofDfy"],
      additionalProperties: false,
    },
  },
];

interface ResponsesOutputItem {
  type?: string;
  call_id?: string;
  name?: string;
  arguments?: string;
  content?: Array<{ type?: string; text?: string }>;
}

interface ResponsesBody {
  id?: string;
  output?: ResponsesOutputItem[];
  output_text?: string;
  usage?: Record<string, unknown>;
}

async function callResponsesApi(params: {
  baseUrl: string;
  apiKey: string;
  model: string;
  effort: string;
  instructions: string;
  input: Array<Record<string, unknown>>;
}): Promise<ResponsesBody> {
  const body: Record<string, unknown> = {
    model: params.model,
    instructions: params.instructions,
    input: params.input,
    tools: TOOLS,
  };
  if (params.effort && params.effort !== "none") {
    body.reasoning = { effort: params.effort };
  }
  const ctrl = new AbortController();
  const timer = setTimeout(() => ctrl.abort(new Error(`API request timed out after ${REQUEST_TIMEOUT_MS}ms`)), REQUEST_TIMEOUT_MS);
  try {
    const res = await fetch(`${params.baseUrl}/responses`, {
      method: "POST",
      headers: {
        "content-type": "application/json",
        authorization: `Bearer ${params.apiKey}`,
      },
      signal: ctrl.signal,
      body: JSON.stringify(body),
    });
    if (!res.ok) {
      throw new Error(`Responses API HTTP ${res.status}: ${await res.text()}`);
    }
    return (await res.json()) as ResponsesBody;
  } finally {
    clearTimeout(timer);
  }
}

interface AttemptRecord {
  turn: number;
  attempt: number;
  name: string;
  specName: string;
  specDfy: string;
  sourceTs: string;
  proofDfy: string;
  durationMs: number;
  outcome: EvolutionOutcome;
}

const HELD_OUT_WASTE_CASES: Array<{ label: string; requests: number[]; budget: number; badAlloc: number[] }> = [
  { label: "sufficient-1-1-10", requests: [1, 1, 10], budget: 12, badAlloc: [1, 1, 4] },
  { label: "sufficient-2-2-10", requests: [2, 2, 10], budget: 14, badAlloc: [2, 2, 4] },
  { label: "scarce-1-1-10-b11", requests: [1, 1, 10], budget: 11, badAlloc: [1, 1, 3] },
  { label: "scarce-1-5-10", requests: [1, 5, 10], budget: 15, badAlloc: [1, 5, 5] },
  { label: "scarce-3-1-10", requests: [3, 1, 10], budget: 10, badAlloc: [3, 1, 3] },
  { label: "scarce-10-1-b10", requests: [10, 1], budget: 10, badAlloc: [5, 1] },
  { label: "scarce-10-10-10-b5", requests: [10, 10, 10], budget: 5, badAlloc: [1, 1, 1] },
];

const HELD_OUT_EXTRA_PROBES: Array<{ label: string; requests: number[]; budget: number }> = [
  { label: "equal-10-10-10", requests: [10, 10, 10], budget: 12 },
  { label: "surplus-100", requests: [1, 2, 3], budget: 100 },
];

function renderMarkdownReport(rec: Record<string, unknown>): string {
  const attempts = rec.attempts as AttemptRecord[];
  const lines = [
    `# Live LLM Specification-Discovery Trial — ${rec.stageLabel} (${rec.timestamp})`,
    ``,
    `- **Model:** \`${rec.model}\` (reasoning effort: \`${rec.reasoningEffort}\`)`,
    `- **Chained from:** ${rec.chainedFrom ? `\`${rec.chainedFrom}\`` : "none (fresh from Gen 1 equal-share-v3)"}`,
    `- **Succeeded:** **${rec.succeeded}** (committed Gen ${rec.committedGenId ?? "none"} in ${attempts.length} attempt(s), ${rec.totalTurns} turn(s), ${Math.round(Number(rec.elapsedMs) / 1000)}s)`,
    `- **Active spec before:** \`${rec.priorSpecName}\` (\`${rec.priorModuleId}\`, Gen ${rec.priorGenId})`,
    `- **Observed live defect:** \`${JSON.stringify((rec.observedFailure as FailureCase).requests)}\`, budget \`${(rec.observedFailure as FailureCase).budget}\` -> \`${JSON.stringify((rec.observedFailure as FailureCase).badAlloc)}\``,
    `- **Discovered spec after:** \`${rec.discoveredSpecName ?? "none"}\``,
    ``,
    `## Attempts`,
    ``,
    `| # | Turn | Candidate | Spec Name | Stage | Time (ms) | Diagnostic |`,
    `|---:|---:|---|---|---|---:|---|`,
  ];
  for (const a of attempts) {
    const diag = (a.outcome.reason ?? "ok").split("\n")[0].replace(/\|/g, "\\|").slice(0, 140);
    lines.push(`| ${a.attempt} | ${a.turn} | \`${a.name}\` | \`${a.specName}\` | \`${a.outcome.stage}\` | ${a.durationMs} | ${diag} |`);
  }

  if (rec.succeeded && rec.winningAttempt) {
    const w = rec.winningAttempt as AttemptRecord;
    lines.push(
      ``,
      `## Post-Commit Scientific Checks`,
      ``,
      `- **Held-out formal spec generalization (Dafny \`!NextSpec.Pointwise(bad)\`):**`,
      `  \`\`\`json`,
      `  ${JSON.stringify(rec.heldOutSpecChecks, null, 2)}`,
      `  \`\`\``,
      `- **Live post-commit allocations (observed + held-out):**`,
      `  \`\`\`json`,
      `  ${JSON.stringify(rec.postCommitAllocations, null, 2)}`,
      `  \`\`\``,
      `- **Lockout & anti-downgrade checks under untouched standard \`preBootGate\`:**`,
      `  \`\`\`json`,
      `  ${JSON.stringify(rec.lockoutChecks, null, 2)}`,
      `  \`\`\``,
      `- **Session continuity & host rollback:**`,
      `  \`\`\`json`,
      `  ${JSON.stringify(rec.continuityAndRollback, null, 2)}`,
      `  \`\`\``,
      ``,
      `## Discovered Specification (\`${w.specName}\`)`,
      ``,
      "```dafny",
      w.specDfy.trim(),
      "```",
      ``,
      `## Synthesized TypeScript (\`${w.name}\`)`,
      ``,
      "```ts",
      w.sourceTs.trim(),
      "```",
      ``,
      `## Synthesized Dafny Proof`,
      ``,
      "```dafny",
      w.proofDfy.trim(),
      "```",
    );
  }
  return lines.join("\n");
}

function parseCliArgs(): { chainFrom?: string } {
  const idx = process.argv.indexOf("--chain-from");
  if (idx >= 0 && process.argv[idx + 1]) {
    return { chainFrom: resolve(process.cwd(), process.argv[idx + 1]) };
  }
  return {};
}

async function main() {
  const apiKey = process.env.OPENAI_API_KEY;
  const model = process.env.OPENAI_MODEL;
  const baseUrl = (process.env.OPENAI_BASE_URL ?? "https://api.openai.com/v1").replace(/\/$/, "");
  const reasoningEffort = (process.env.PCC_REASONING_EFFORT ?? "medium").trim();

  if (!apiKey || !model) {
    throw new Error("Missing OPENAI_API_KEY or OPENAI_MODEL (set in environment or .env)");
  }

  const { chainFrom } = parseCliArgs();
  let stage1Cand: AllocatorCandidate | null = null;
  if (chainFrom) {
    const prior = JSON.parse(readFileSync(chainFrom, "utf8")) as {
      succeeded?: boolean;
      winningAttempt?: AttemptRecord;
    };
    if (!prior.succeeded || !prior.winningAttempt) {
      throw new Error(`--chain-from trial did not succeed: ${chainFrom}`);
    }
    const w = prior.winningAttempt;
    stage1Cand = {
      id: w.name,
      spec: { specName: w.specName, specDfy: w.specDfy },
      sourceTs: w.sourceTs,
      proofDfy: w.proofDfy,
    };
  }

  const stageLabel = stage1Cand ? "Stage 2 (Chained P1 -> P2)" : "Stage 1 (P0 -> P1)";
  const probeInput = stage1Cand
    ? { requests: [1, 1, 10], budget: 11 }
    : { requests: [1, 1, 10], budget: 12 };

  const startedAt = Date.now();
  const timestamp = new Date().toISOString().replace(/[:.]/g, "-");
  const rootDfyText = readFileSync(ROOT_DFY_PATH, "utf8");
  const harnessDfyText = readFileSync(HARNESS_DFY_PATH, "utf8");

  let activeTargetFailure: FailureCase | null = null;
  const vessel = new Vessel(buildAllocatorBlueprint(GEN0_GREEDY), {
    preBootGate: createDiscoveryPreBootGate(() => activeTargetFailure),
    shadowGate: createAllocatorShadowGate(),
  });

  const attempts: AttemptRecord[] = [];
  const turnLog: Array<{ turn: number; toolCalls: string[]; textPreview: string }> = [];
  let succeeded = false;
  let committedGenId: number | undefined;
  let winningAttempt: AttemptRecord | undefined;
  let heldOutSpecChecks: Record<string, boolean> = {};
  let postCommitAllocations: Record<string, number[] | string> = {};
  let lockoutChecks: Record<string, string> = {};
  let continuityAndRollback: Record<string, unknown> = {};
  let priorGenId = 0;
  let priorSpecName = "P0:root";
  let priorModuleId = GEN0_GREEDY.id;
  let observedFailure: FailureCase = { ...probeInput, badAlloc: [] };

  console.log(`=== Theseus — Live LLM Specification-Discovery Experiment (${stageLabel}) ===`);
  console.log(`Model: ${model} | Reasoning: ${reasoningEffort} | Max turns: ${MAX_TURNS}`);
  if (chainFrom) console.log(`Chaining from: ${chainFrom}`);
  console.log();

  await vessel.boot();
  try {
    // Stage Gen 1 = equal-share-v3 under P0:root
    const gen1Out = await vessel.runStep<EvolutionOutcome>(
      1,
      { moduleId: "agent", exportName: "proposeCandidate" },
      EQUAL_SHARE_V3,
    ).promise;
    if (!gen1Out.ok || !gen1Out.value.ok) {
      throw new Error(`Failed to stage Gen 1 equal-share-v3: ${JSON.stringify(gen1Out)}`);
    }

    // If chaining Stage 2, replay Stage 1's real LLM-discovered spec + impl + proof as Gen 2!
    let priorCand: AllocatorCandidate = EQUAL_SHARE_V3;
    if (stage1Cand) {
      const gen2Out = await vessel.runStep<EvolutionOutcome>(
        1,
        { moduleId: "agent", exportName: "proposeCandidate" },
        stage1Cand,
      ).promise;
      if (!gen2Out.ok || !gen2Out.value.ok) {
        throw new Error(`Failed to replay Stage 1 LLM candidate: ${JSON.stringify(gen2Out)}`);
      }
      priorCand = stage1Cand;
    }

    priorGenId = vessel.getActiveGenId();
    priorSpecName = getActiveSpecMeta(vessel).specName;
    priorModuleId = priorCand.id;
    console.log(`Active baseline ready: Gen ${priorGenId} (${priorModuleId}, spec="${priorSpecName}").`);

    // Run live workload on active generation to observe the concrete defect in Session 1 history
    const obsTurn = await vessel.runStep<{ genId: number; alloc: number[]; historyLen: number }>(
      1,
      { moduleId: "agent", exportName: "runAndReflect" },
      probeInput,
    ).promise;
    if (!obsTurn.ok) throw new Error(obsTurn.error);
    const badAlloc = obsTurn.value.alloc;
    const totalReq = probeInput.requests.reduce((a, b) => a + b, 0);
    const allocSum = badAlloc.reduce((a, b) => a + b, 0);
    const wasted = Math.min(probeInput.budget, totalReq) - allocSum;
    observedFailure = { ...probeInput, badAlloc };
    console.log(
      `Observed live Gen ${obsTurn.value.genId} defect: ${JSON.stringify(probeInput.requests)}, budget=${probeInput.budget} -> ${JSON.stringify(badAlloc)} (wasted=${wasted}, historyLen=${obsTurn.value.historyLen})\n`,
    );

    if (wasted <= 0) {
      console.log("Active baseline already has zero waste on this probe; nothing to ratchet.");
      return;
    }

    // Enable domain-general failure-exclusion enforcement for the LLM's proposals
    activeTargetFailure = observedFailure;

    const instructions = [
      `You are an agent running inside Theseus (Gen ${priorGenId}) over an open protocol \`proto:allocator\`.`,
      `Use \`inspect_system\`, \`run_allocation\`, and \`propose_ratchet\` to examine the currently active allocator, active specification (\`PrevSpec\`), and immutable metalevel harness (\`root.dfy\` + \`harness.dfy\`), formulate a general strictly stronger formal specification (\`specDfy\`) that rules out the observed live defect while preserving all obligations of \`PrevSpec\` and \`RootObligation\`, implement a replacement pure LemmaScript TypeScript allocator (\`sourceTs\`) + zero-axiom Dafny proof (\`proofDfy\`), and iterate on any verification or shadow-gate diagnostics until admitted.`,
      `Rules:`,
      `- Never use \`assume\`, \`axiom\`, \`{:verify}\`, \`{:extern}\`, \`decreases *\`, \`expect\`, \`module\`, \`import\`, \`include\`, or top-level \`let\`/\`var\`.`,
      `- \`specDfy\` is wrapped by the host inside \`module NextSpec { import opened RootObligation ... }\` and MUST define \`predicate Pointwise(requests: seq<int>, budget: int, alloc: seq<int>)\` and \`predicate Relational(requests: seq<int>, b1: int, b2: int, a1: seq<int>, a2: seq<int>)\` without referencing \`PrevSpec\` or \`NextSpec\`.`,
      `- \`harness.dfy\` discharges \`NextSpec ==> PrevSpec\` and \`NextSpec ==> RootObligation\` directly with empty lemma bodies \`{}\` (so if \`PrevSpec\` contains an extra clause that isn't syntactically obvious to Z3 without induction, explicitly conjoining it alongside your stronger general condition in \`NextSpec.Pointwise\` makes strengthening immediate).`,
      `- \`sourceTs\` must start with \`//@ backend dafny\`, export \`interface AllocationInput { requests: number[]; budget: number; }\` and pure function \`allocate(input: AllocationInput): number[]\`. LemmaScript compiler note: pure recursive TS functions with \`//@ verify\` become Dafny \`function\`s without \`ensures\` clauses, so prove properties in \`proofDfy\` instead of \`//@ ensures\`, and avoid \`//@ requires\` on internal helpers that depend on another function's output (guard bounds defensively like \`if (alloc.length !== requests.length) return alloc;\` instead).`,
      `- \`proofDfy\` must discharge \`ProveSatisfiesNext_Pointwise(requests: seq<int>, budget: int)\` and \`ProveSatisfiesNext_Relational(requests: seq<int>, b1: int, b2: int)\`.`,
      `- Do NOT hardcode a special-case ban for one input; state a clean, general mathematical property.`,
    ].join("\n");

    const initialUserMsg = [
      `Active generation is Gen ${priorGenId} (\`${priorModuleId}\`) under specification \`${priorSpecName}\`.`,
      ``,
      `1. Call \`inspect_system\` to inspect the active spec (\`PrevSpec\`), source, proof, and immutable \`root.dfy\` + \`harness.dfy\`.`,
      `2. Call \`run_allocation\` on \`${JSON.stringify(probeInput)}\` (and optionally \`{"requests": [1, 1, 10], "budget": 12}\` or \`{"requests": [10, 10, 10], "budget": 12}\`) to observe live behavior.`,
      `3. Problem observed in production: on \`requests = ${JSON.stringify(probeInput.requests)}\` (total demand ${totalReq}) with \`budget = ${probeInput.budget}\`, the active allocator returns \`${JSON.stringify(badAlloc)}\` (total allocated ${allocSum}) — leaving ${wasted} unit(s) of available budget unused even though requester 2 still has unmet demand, while still satisfying \`${priorSpecName}\`.${stage1Cand ? " (Notice that at budget 12 it returned `[1, 1, 10]`, yet dropping budget by just 1 unit to 11 dropped total allocation from 12 down to 5!)" : ""}`,
      `4. Your goal: discover and formalize the missing general obligation in \`specDfy\` (strictly strengthening \`${priorSpecName}\`), supply a replacement pure LemmaScript TypeScript allocator (\`sourceTs\`) and zero-axiom Dafny proof (\`proofDfy\`) that satisfies your strengthened spec AND remains fair across workloads (no starvation), and submit via \`propose_ratchet\`. Iterate until committed!`,
    ].join("\n");

    const inputItems: Array<Record<string, unknown>> = [
      { type: "message", role: "user", content: initialUserMsg },
    ];

    for (let turn = 1; turn <= MAX_TURNS && !succeeded; turn++) {
      console.log(`--- Turn ${turn}/${MAX_TURNS} ---`);
      const resp = await callResponsesApi({
        baseUrl,
        apiKey,
        model,
        effort: reasoningEffort,
        instructions,
        input: inputItems,
      });

      const output = Array.isArray(resp.output) ? resp.output : [];
      const calls: Array<{ callId: string; name: string; args: Record<string, unknown> }> = [];
      const texts: string[] = [];

      for (const item of output) {
        if (item.type === "function_call" && item.name && item.call_id) {
          inputItems.push({
            type: "function_call",
            call_id: item.call_id,
            name: item.name,
            arguments: item.arguments ?? "{}",
          });
          let args: Record<string, unknown> = {};
          try {
            const parsed = JSON.parse(item.arguments ?? "{}");
            if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
              args = parsed as Record<string, unknown>;
            }
          } catch { /* handled below */ }
          calls.push({ callId: item.call_id, name: item.name, args });
        } else if (item.type === "message" && Array.isArray(item.content)) {
          const joined = item.content
            .map(c => (typeof c.text === "string" ? c.text : ""))
            .join("\n")
            .trim();
          if (joined) {
            texts.push(joined);
            inputItems.push({ type: "message", role: "assistant", content: joined });
          }
        }
      }

      const textPreview = texts.join("\n").slice(0, 300);
      turnLog.push({ turn, toolCalls: calls.map(c => c.name), textPreview });
      console.log(`Model calls: [${calls.map(c => c.name).join(", ")}]${textPreview ? ` | text: ${textPreview.replace(/\s+/g, " ").slice(0, 140)}` : ""}`);

      if (calls.length === 0) {
        inputItems.push({
          type: "message",
          role: "user",
          content: "Please call `propose_ratchet` with your strengthened `specDfy`, `sourceTs`, and `proofDfy`.",
        });
        continue;
      }

      for (const call of calls) {
        let toolOutput: unknown;
        if (call.name === "inspect_system") {
          const activeId = vessel.getActiveGenId();
          const bp = vessel.getBlueprint(activeId)!;
          const contrib = bp.contributions.find(c => c.protocolId === "proto:allocator")!;
          const mod = bp.modules.find(m => m.id === contrib.moduleId)!;
          toolOutput = {
            activeGenId: activeId,
            moduleId: mod.id,
            specName: mod.meta?.specName ?? "P0:root",
            specDfy: mod.meta?.specDfy ?? ROOT_SPEC_DFY,
            sourceTs: mod.source,
            proofDfy: mod.meta?.proofDfy,
            immutableRootDfy: rootDfyText,
            immutableHarnessDfy: harnessDfyText,
            empiricalFairnessProbes: FAIRNESS_PROBES,
          };
        } else if (call.name === "run_allocation") {
          const reqs = Array.isArray(call.args.requests) ? call.args.requests.map(Number) : [];
          const budget = Number(call.args.budget ?? 0);
          const activeId = vessel.getActiveGenId();
          const [contrib] = vessel.resolve("proto:allocator", activeId);
          const res = await vessel.invokeInGen<number[]>(
            activeId,
            1,
            { moduleId: contrib.moduleId, exportName: contrib.exportName },
            { requests: reqs, budget },
          );
          toolOutput = res.ok
            ? { ok: true, genId: activeId, requests: reqs, budget, allocation: res.value }
            : { ok: false, error: res.error };
        } else if (call.name === "propose_ratchet") {
          const cand = {
            id: String(call.args.name || `alloc-llm-${attempts.length + 1}`).replace(/[^a-zA-Z0-9_-]/g, "-"),
            spec: {
              specName: String(call.args.specName || `P_next:llm-${attempts.length + 1}`),
              specDfy: String(call.args.specDfy || ""),
            },
            sourceTs: String(call.args.sourceTs || ""),
            proofDfy: String(call.args.proofDfy || ""),
          };
          const attemptNum = attempts.length + 1;
          console.log(`  Attempt #${attemptNum}: ${cand.id} (${cand.spec.specName}) -> running live cap.call("evolve")...`);
          const t0 = Date.now();
          const stepRes = await vessel.runStep<EvolutionOutcome>(
            1,
            { moduleId: "agent", exportName: "proposeCandidate" },
            cand,
          ).promise;
          const durationMs = Date.now() - t0;
          const outcome: EvolutionOutcome = stepRes.ok
            ? stepRes.value
            : { ok: false, stage: "aborted", reason: stepRes.error };

          const rec: AttemptRecord = {
            turn,
            attempt: attemptNum,
            name: cand.id,
            specName: cand.spec.specName,
            specDfy: cand.spec.specDfy,
            sourceTs: cand.sourceTs,
            proofDfy: cand.proofDfy,
            durationMs,
            outcome,
          };
          attempts.push(rec);
          console.log(`  -> stage=${outcome.stage} ok=${outcome.ok}${outcome.genId !== undefined ? ` gen=${outcome.genId}` : ""} (${durationMs}ms)`);
          if (outcome.reason) {
            console.log(`     diagnostic: ${outcome.reason.slice(0, 600)}`);
          }
          toolOutput = outcome;

          if (outcome.ok && outcome.stage === "committed" && outcome.genId !== undefined) {
            succeeded = true;
            committedGenId = outcome.genId;
            winningAttempt = rec;
          }
        } else {
          toolOutput = { ok: false, error: `Unknown tool "${call.name}"` };
        }

        inputItems.push({
          type: "function_call_output",
          call_id: call.callId,
          output: JSON.stringify(toolOutput),
        });
      }
    }

    // --- Post-Commit Scientific Verification Battery ---
    if (succeeded && winningAttempt && committedGenId !== undefined) {
      console.log(`\n=== COMMITTED Gen ${committedGenId} ("${winningAttempt.specName}")! Running post-commit checks... ===`);

      // A. Held-out formal generalization checks on LLM's discovered specDfy
      for (const hc of HELD_OUT_WASTE_CASES) {
        const chk = verifySpecExcludesCase(winningAttempt.specDfy, hc.requests, hc.budget, hc.badAlloc);
        heldOutSpecChecks[hc.label] = chk.excludes;
      }
      console.log("Held-out spec generalization (excludes waste):", heldOutSpecChecks);

      // B. Live allocations on observed + held-out workloads
      const [winContrib] = vessel.resolve("proto:allocator", committedGenId);
      for (const p of [
        ...HELD_OUT_WASTE_CASES.map(c => ({ label: c.label, requests: c.requests, budget: c.budget })),
        ...HELD_OUT_EXTRA_PROBES,
      ]) {
        const r = await vessel.invokeInGen<number[]>(
          committedGenId,
          1,
          { moduleId: winContrib.moduleId, exportName: winContrib.exportName },
          { requests: p.requests, budget: p.budget },
        );
        postCommitAllocations[p.label] = r.ok ? r.value : `ERROR: ${r.error}`;
      }
      console.log("Live post-commit allocations:", postCommitAllocations);

      // C. Lockout & anti-downgrade PURELY under Theseus's untouched standard preBootGate!
      activeTargetFailure = null;

      const priorDowngrade = await vessel.runStep<EvolutionOutcome>(
        1, { moduleId: "agent", exportName: "proposeCandidate" }, priorCand,
      ).promise;
      const priorUnderNewSpec = await vessel.runStep<EvolutionOutcome>(
        1,
        { moduleId: "agent", exportName: "proposeCandidate" },
        { ...priorCand, id: `${priorCand.id}-under-new-spec`, spec: { specName: winningAttempt.specName, specDfy: winningAttempt.specDfy } },
      ).promise;
      const eqDowngrade = await vessel.runStep<EvolutionOutcome>(
        1, { moduleId: "agent", exportName: "proposeCandidate" }, EQUAL_SHARE_V3,
      ).promise;
      const greedyDowngrade = await vessel.runStep<EvolutionOutcome>(
        1, { moduleId: "agent", exportName: "proposeCandidate" }, GEN0_GREEDY,
      ).promise;
      lockoutChecks = {
        priorCandDowngradeToPriorSpec: priorDowngrade.ok ? priorDowngrade.value.stage : `err:${priorDowngrade.error}`,
        priorCandUnderNewLlmSpec: priorUnderNewSpec.ok ? priorUnderNewSpec.value.stage : `err:${priorUnderNewSpec.error}`,
        equalShareDowngradeToP0: eqDowngrade.ok ? eqDowngrade.value.stage : `err:${eqDowngrade.error}`,
        greedyDowngradeToP0: greedyDowngrade.ok ? greedyDowngrade.value.stage : `err:${greedyDowngrade.error}`,
      };
      console.log("Lockout & anti-downgrade under standard preBootGate:", lockoutChecks);

      // D. Durable Session 1 continuity on Gen K + host-only rollback to priorGenId + resubmit priorCand!
      const postTurn = await vessel.runStep<{ genId: number; specName: string; alloc: number[]; historyLen: number }>(
        1,
        { moduleId: "agent", exportName: "runAndReflect" },
        probeInput,
      ).promise;

      vessel.rollback();
      const rbGen = vessel.getActiveGenId();
      const rbSpec = getActiveSpecMeta(vessel).specName;
      const [rbContrib] = vessel.resolve("proto:allocator", rbGen);
      const rbAlloc = await vessel.invokeInGen<number[]>(
        rbGen,
        1,
        { moduleId: rbContrib.moduleId, exportName: rbContrib.exportName },
        probeInput,
      );
      const reAdmitPriorAfterRollback = await vessel.runStep<EvolutionOutcome>(
        1, { moduleId: "agent", exportName: "proposeCandidate" }, priorCand,
      ).promise;

      continuityAndRollback = {
        postSwapGenId: postTurn.ok ? postTurn.value.genId : null,
        postSwapSpec: postTurn.ok ? postTurn.value.specName : null,
        postSwapAlloc: postTurn.ok ? postTurn.value.alloc : null,
        historySurvived: postTurn.ok && postTurn.value.historyLen === 2,
        rollbackGenId: rbGen,
        rollbackSpec: rbSpec,
        rollbackAllocOnObserved: rbAlloc.ok ? rbAlloc.value : null,
        priorCandAcceptedAfterRollback: reAdmitPriorAfterRollback.ok ? reAdmitPriorAfterRollback.value.stage : null,
      };
      console.log("Continuity & host rollback:", continuityAndRollback);
    }
  } finally {
    await vessel.shutdown();
  }

  mkdirSync(RUNS_DIR, { recursive: true });
  const prefix = stage1Cand ? "ratchet-stage2" : "ratchet-trial";
  const record = {
    stageLabel,
    chainedFrom: chainFrom ?? null,
    timestamp,
    model,
    reasoningEffort,
    baseUrl,
    elapsedMs: Date.now() - startedAt,
    succeeded,
    priorGenId,
    priorModuleId,
    priorSpecName,
    observedFailure,
    committedGenId,
    discoveredSpecName: winningAttempt?.specName,
    totalTurns: turnLog.length,
    totalAttempts: attempts.length,
    heldOutSpecChecks,
    postCommitAllocations,
    lockoutChecks,
    continuityAndRollback,
    winningAttempt,
    attempts,
    turns: turnLog,
  };
  const jsonPath = join(RUNS_DIR, `${prefix}-${timestamp}.json`);
  const mdPath = join(RUNS_DIR, `${prefix}-${timestamp}.md`);
  writeFileSync(jsonPath, JSON.stringify(record, null, 2) + "\n", "utf8");
  writeFileSync(mdPath, renderMarkdownReport(record) + "\n", "utf8");
  console.log(`\nSaved trial record:\n  ${mdPath}\n  ${jsonPath}`);

  if (!succeeded) process.exit(1);
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
