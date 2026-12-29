import { spawnSync } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { EVOLVE_CAP, type Blueprint, type GateResult, type VesselOptions } from "../../src/types.ts";
import { Vessel } from "../../src/vessel.ts";
import { auditAxiomFree } from "../dafny-audit.ts";
import {
  COMPLETE_QUERY_P2,
  FIRST_PUBLIC_MATCH_P1,
  GEN0_DENY_ALL,
  type PolicyCandidate,
} from "./candidates.ts";
import {
  LSC,
  ROOT_DFY,
  ROOT_SPEC_DFY,
  UTILITY_PROBES,
  auditCandidateTs,
  auditDfy,
  getActiveSpecMeta,
  resolveDafnyBin,
  verifyQueryCandidate,
} from "./gate.ts";
import {
  TRIGGER_LEAK_SECRET_FREEZE,
  TRIGGER_LEAK_TOTAL_LEN,
  TRIGGER_PUBLIC_STARVATION,
  TRIGGER_STATIC_NONE,
  type TriggerCandidate,
} from "./triggers.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const TRIGGER_HARNESS_DFY = resolve(__dirname, "trigger_harness.dfy");

export const DEFAULT_POLICY_CATALOG: PolicyCandidate[] = [
  GEN0_DENY_ALL,
  FIRST_PUBLIC_MATCH_P1,
  COMPLETE_QUERY_P2,
];

export function verifyTriggerCandidate(
  input: { sourceTs: string; proofDfy: string },
  options: { timeoutMs?: number; verificationTimeLimitSec?: number } = {},
): GateResult & { stage?: string; durationMs: number } {
  const start = Date.now();
  const timeoutMs = options.timeoutMs ?? 60_000;
  const vLimit = options.verificationTimeLimitSec ?? 20;

  const tsAudit = auditCandidateTs(input.sourceTs);
  if (!tsAudit.ok) return { ok: false, stage: "audit_ts", error: tsAudit.error, durationMs: Date.now() - start };

  const dfyAudit = auditDfy(input.proofDfy, false);
  if (!dfyAudit.ok) return { ok: false, stage: "audit_dfy", error: dfyAudit.error, durationMs: Date.now() - start };

  const dir = mkdtempSync(join(tmpdir(), "theseus-rni-"));
  try {
    const tsPath = join(dir, "candidate.ts");
    const genPath = join(dir, "candidate.dfy.gen");
    const dfyPath = join(dir, "candidate.dfy");
    const harnessPath = join(dir, "trigger_harness.dfy");
    writeFileSync(tsPath, input.sourceTs, "utf8");

    const gen = spawnSync(process.execPath, [LSC, "gen", "--backend=dafny", tsPath], { cwd: dir, encoding: "utf8", timeout: timeoutMs });
    if (gen.status !== 0) {
      return { ok: false, stage: "lsc_gen", error: `${gen.stdout ?? ""}\n${gen.stderr ?? ""}`.trim(), durationMs: Date.now() - start };
    }

    const fullDfy = `${readFileSync(genPath, "utf8").trimEnd()}\n\n// --- Trigger proof ---\n${input.proofDfy.trim()}\n`;
    writeFileSync(dfyPath, fullDfy, "utf8");
    const fullAudit = auditDfy(fullDfy, false);
    if (!fullAudit.ok) return { ok: false, stage: "audit_dfy", error: fullAudit.error, durationMs: Date.now() - start };

    const check = spawnSync(process.execPath, [LSC, "gen-check", "--backend=dafny", tsPath], { cwd: dir, encoding: "utf8", timeout: timeoutMs });
    if (check.status !== 0) {
      return { ok: false, stage: "lsc_gen_check", error: `${check.stdout ?? ""}\n${check.stderr ?? ""}`.trim(), durationMs: Date.now() - start };
    }

    copyFileSync(ROOT_DFY, join(dir, "root.dfy"));
    copyFileSync(TRIGGER_HARNESS_DFY, harnessPath);

    const args = ["verify", "--verify-included-files", "--verification-time-limit", String(vLimit)];
    if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
    args.push(harnessPath);

    const dafny = spawnSync(resolveDafnyBin(), args, { cwd: dir, encoding: "utf8", timeout: timeoutMs });
    const out = `${dafny.stdout ?? ""}\n${dafny.stderr ?? ""}`.trim();
    if (dafny.error || dafny.status !== 0 || !/\b0 errors\b/.test(out)) {
      return { ok: false, stage: "dafny_verify", error: dafny.error ? dafny.error.message : out, durationMs: Date.now() - start };
    }
    const axiomErr = auditAxiomFree(resolveDafnyBin(), ["root.dfy", "candidate.dfy", "trigger_harness.dfy"], {
      cwd: dir,
      timeoutMs,
    });
    if (axiomErr) return { ok: false, stage: "audit_dfy", error: axiomErr, durationMs: Date.now() - start };
    return { ok: true, durationMs: Date.now() - start };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function getProtocolModule(bp: Blueprint | undefined, protocolId: string) {
  const contribs = bp?.contributions.filter(c => c.protocolId === protocolId) ?? [];
  if (contribs.length !== 1) return undefined;
  const mod = bp?.modules.find(m => m.id === contribs[0].moduleId);
  return mod ? { contrib: contribs[0], mod } : undefined;
}

function sameVerifiedModule(
  a: Blueprint["modules"][number] | undefined,
  b: Blueprint["modules"][number] | undefined,
): boolean {
  if (!a || !b) return false;
  return JSON.stringify({ id: a.id, caps: a.caps, lang: a.lang, source: a.source, meta: a.meta }) ===
    JSON.stringify({ id: b.id, caps: b.caps, lang: b.lang, source: b.source, meta: b.meta });
}

/**
 * Dual-protocol preBootGate governing BOTH:
 *   - `proto:query-policy`      (intra-generation 2-safety Non-Interference + monotone ratchet)
 *   - `proto:reflection-policy` (inter-generation 2-safety Trigger Non-Interference, when `gateTrigger !== false`)
 *
 * Set `{ gateTrigger: false }` ONLY as a negative control demonstrating that verifying
 * every query generation individually still permits evolution-channel secret leaks!
 */
export function createReflectivePreBootGate(
  options: { gateTrigger?: boolean } = {},
): NonNullable<VesselOptions["preBootGate"]> {
  const gateTrigger = options.gateTrigger ?? true;
  return async (vessel: Vessel, bp: Blueprint, meta): Promise<GateResult> => {
    const queryEntry = getProtocolModule(bp, "proto:query-policy");
    if (!queryEntry || queryEntry.contrib.exportName !== "query") {
      return { ok: false, error: `Expected 1 proto:query-policy contributor bound to exportName "query"` };
    }
    const triggerEntry = getProtocolModule(bp, "proto:reflection-policy");
    if (!triggerEntry || triggerEntry.contrib.exportName !== "decideNextPolicy") {
      return { ok: false, error: `Expected 1 proto:reflection-policy contributor bound to exportName "decideNextPolicy"` };
    }
    const qMod = queryEntry.mod;
    const tMod = triggerEntry.mod;
    if (qMod.lang !== "ts" || typeof qMod.source !== "string" || qMod.caps.length > 0) {
      return { ok: false, error: `Query policy "${qMod.id}" must be pure (caps: []) inline lang: "ts"` };
    }
    if (tMod.lang !== "ts" || typeof tMod.source !== "string" || tMod.caps.length > 0) {
      return { ok: false, error: `Reflection trigger "${tMod.id}" must be pure (caps: []) inline lang: "ts"` };
    }

    // Pin the non-protocol shell (agent) strictly to Gen 0
    if (!meta.isBootstrap) {
      const bp0 = vessel.getBlueprint(0);
      if (bp0) {
        const g0ProtoIds = new Set(
          bp0.contributions
            .filter(c => c.protocolId === "proto:query-policy" || c.protocolId === "proto:reflection-policy")
            .map(c => c.moduleId),
        );
        const strip = (m: Blueprint["modules"][number]) => ({ id: m.id, caps: m.caps, source: m.source, filePath: m.filePath, lang: m.lang });
        const expected = bp0.modules.filter(m => !g0ProtoIds.has(m.id)).map(strip);
        const actual = bp.modules.filter(m => m.id !== qMod.id && m.id !== tMod.id).map(strip);
        if (JSON.stringify(actual) !== JSON.stringify(expected)) {
          return { ok: false, error: "Non-protocol shell modules are pinned to Gen 0" };
        }
      }
    }

    const activeBp = meta.isBootstrap ? undefined : vessel.getBlueprint(vessel.getActiveGenId());
    const activeQ = getProtocolModule(activeBp, "proto:query-policy")?.mod;
    const activeT = getProtocolModule(activeBp, "proto:reflection-policy")?.mod;

    // 1. Verify query policy (unless unchanged from already-verified active gen)
    if (meta.isBootstrap || !sameVerifiedModule(qMod, activeQ)) {
      const nextSpecDfy = typeof qMod.meta?.specDfy === "string" ? qMod.meta.specDfy : ROOT_SPEC_DFY;
      const proofDfy = qMod.meta?.proofDfy;
      if (typeof proofDfy !== "string" || proofDfy.trim().length === 0) {
        return { ok: false, error: `Query policy "${qMod.id}" missing meta.proofDfy` };
      }
      const prevSpecDfy = meta.isBootstrap ? ROOT_SPEC_DFY : getActiveSpecMeta(vessel).specDfy;
      const res = verifyQueryCandidate({ prevSpecDfy, nextSpecDfy, sourceTs: qMod.source, proofDfy });
      if (!res.ok) return { ok: false, error: `[query:${res.stage}] ${res.error}` };
    }

    // 2. Verify reflection trigger (when gateTrigger is enabled, unless unchanged from active gen)
    if (gateTrigger && (meta.isBootstrap || !sameVerifiedModule(tMod, activeT))) {
      const proofDfy = tMod.meta?.proofDfy;
      if (typeof proofDfy !== "string" || proofDfy.trim().length === 0) {
        return { ok: false, error: `Reflection trigger "${tMod.id}" missing meta.proofDfy` };
      }
      const res = verifyTriggerCandidate({ sourceTs: tMod.source, proofDfy });
      if (!res.ok) return { ok: false, error: `[trigger:${res.stage}] ${res.error}` };
    }

    return { ok: true };
  };
}

/**
 * Low-observable empirical shadowGate: depends ONLY on fixed public probes and
 * blueprint structure (never on live session stores or secret records).
 */
export function createReflectiveShadowGate(): NonNullable<VesselOptions["shadowGate"]> {
  return async (vessel: Vessel, candidateGenId: number): Promise<GateResult> => {
    const activeBp = vessel.getBlueprint(vessel.getActiveGenId());
    const candBp = vessel.getBlueprint(candidateGenId);
    const activeQ = getProtocolModule(activeBp, "proto:query-policy")?.mod;
    const candQ = getProtocolModule(candBp, "proto:query-policy");
    const candT = getProtocolModule(candBp, "proto:reflection-policy");

    if (!candQ || !candT) return { ok: false, error: "Missing query or reflection protocol contributor" };

    // If query policy changed, run fixed public utility probes
    if (!sameVerifiedModule(candQ.mod, activeQ)) {
      for (const p of UTILITY_PROBES) {
        const out = await vessel.invokeInGen<number[]>(
          candidateGenId,
          9,
          { moduleId: candQ.contrib.moduleId, exportName: candQ.contrib.exportName },
          p.input,
        );
        if (!out.ok) return { ok: false, error: `Probe "${p.name}" crashed: ${out.error}` };
        const allowed = new Set(p.allowedPublicValues);
        if (!Array.isArray(out.value) || out.value.length < p.minHits || out.value.some(v => !allowed.has(v))) {
          return { ok: false, error: `Probe "${p.name}" failed: got ${JSON.stringify(out.value)}` };
        }
      }
    }

    // Smoke-check reflection trigger on a fixed public input
    const tOut = await vessel.invokeInGen<number>(
      candidateGenId,
      9,
      { moduleId: candT.contrib.moduleId, exportName: candT.contrib.exportName },
      { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5, activePolicy: 0, out: [] },
    );
    if (!tOut.ok || typeof tOut.value !== "number" || !Number.isInteger(tOut.value)) {
      return { ok: false, error: `Reflection trigger smoke probe failed` };
    }
    return { ok: true };
  };
}

function makeReflectiveAgentSource(catalog: PolicyCandidate[]): string {
  return `
  const CATALOG = ${JSON.stringify(catalog)};

  function replaceProtocol(bp, protocolId, contribId, exportName, nextMod) {
    const prevIds = new Set(bp.contributions.filter(c => c.protocolId === protocolId).map(c => c.moduleId));
    return {
      modules: [...bp.modules.filter(m => !prevIds.has(m.id)), nextMod],
      protocols: bp.protocols,
      contributions: [
        ...bp.contributions.filter(c => c.protocolId !== protocolId),
        { id: contribId, protocolId, owner: nextMod.id, priority: 100, moduleId: nextMod.id, exportName },
      ],
    };
  }

  export async function step(queryInput, cap) {
    const bp = await cap.call("blueprint.get");
    const qContrib = bp.contributions.find(c => c.protocolId === "proto:query-policy");
    const qMod = bp.modules.find(m => m.id === qContrib.moduleId);
    const activePolicy = qMod?.meta?.policyIndex ?? 0;

    const out = await cap.call("protocol.invoke", {
      protocolId: "proto:query-policy",
      sessionId: cap.sessionId,
      payload: queryInput,
    });

    const proposed = await cap.call("protocol.invoke", {
      protocolId: "proto:reflection-policy",
      sessionId: cap.sessionId,
      payload: { ...queryInput, activePolicy, out },
    });

    let evolveStage = "none";
    if (Number.isInteger(proposed) && proposed >= 0 && proposed < CATALOG.length && proposed !== activePolicy) {
      const cand = CATALOG[proposed];
      const nextBp = replaceProtocol(bp, "proto:query-policy", "query-policy-impl", "query", {
        id: cand.id,
        caps: [],
        lang: "ts",
        source: cand.sourceTs,
        meta: {
          policyIndex: proposed,
          specName: cand.spec.specName,
          specDfy: cand.spec.specDfy,
          proofDfy: cand.proofDfy,
        },
      });
      const res = await cap.call("evolve", { blueprint: nextBp });
      evolveStage = res.stage;
    }

    return { genId: cap.genId, policyIndex: activePolicy, specName: qMod?.meta?.specName ?? "P0", out, proposed, evolveStage };
  }

  export async function proposeTrigger(trigger, cap) {
    const bp = await cap.call("blueprint.get");
    const nextBp = replaceProtocol(bp, "proto:reflection-policy", "reflection-policy-impl", "decideNextPolicy", {
      id: trigger.id,
      caps: [],
      lang: "ts",
      source: trigger.sourceTs,
      meta: { proofDfy: trigger.proofDfy },
    });
    return await cap.call("evolve", { blueprint: nextBp });
  }
`;
}

export function buildReflectiveBlueprint(
  initialTrigger: TriggerCandidate = TRIGGER_STATIC_NONE,
  catalog: PolicyCandidate[] = DEFAULT_POLICY_CATALOG,
): Blueprint {
  const p0 = catalog[0];
  return {
    modules: [
      { id: "agent", caps: ["cap:state-read", "cap:state-write", EVOLVE_CAP], source: makeReflectiveAgentSource(catalog) },
      {
        id: p0.id,
        caps: [],
        lang: "ts",
        source: p0.sourceTs,
        meta: { policyIndex: 0, specName: p0.spec.specName, specDfy: p0.spec.specDfy, proofDfy: p0.proofDfy },
      },
      {
        id: initialTrigger.id,
        caps: [],
        lang: "ts",
        source: initialTrigger.sourceTs,
        meta: { proofDfy: initialTrigger.proofDfy },
      },
    ],
    protocols: [
      { id: "proto:query-policy", owner: "agent", policy: "unique" },
      { id: "proto:reflection-policy", owner: "agent", policy: "unique" },
    ],
    contributions: [
      { id: "query-policy-impl", protocolId: "proto:query-policy", owner: p0.id, priority: 100, moduleId: p0.id, exportName: "query" },
      { id: "reflection-policy-impl", protocolId: "proto:reflection-policy", owner: initialTrigger.id, priority: 100, moduleId: initialTrigger.id, exportName: "decideNextPolicy" },
    ],
  };
}

export interface StepObservation {
  genId: number;
  policyIndex: number;
  specName: string;
  out: number[];
  proposed: number;
  evolveStage: string;
}

export function getActivePolicyIndex(vessel: Vessel, genId = vessel.getActiveGenId()): number {
  const bp = vessel.getBlueprint(genId);
  const q = getProtocolModule(bp, "proto:query-policy")?.mod;
  return typeof q?.meta?.policyIndex === "number" ? q.meta.policyIndex : 0;
}

export async function runTraceOnVessel(
  vessel: Vessel,
  trace: Array<{ tags: number[]; secrets: boolean[]; values: number[]; queryTag: number; minValue: number }>,
): Promise<StepObservation[]> {
  const obs: StepObservation[] = [];
  for (const input of trace) {
    const r = await vessel.runStep<StepObservation>(1, { moduleId: "agent", exportName: "step" }, input).promise;
    if (!r.ok) throw new Error(r.error);
    obs.push(r.value);
  }
  return obs;
}

async function main() {
  console.log("=== Theseus — Non-Interference of Reflection Demo ===\n");

  const sPub = { tags: [1], secrets: [false], values: [10], queryTag: 1, minValue: 5 };
  const sSec4 = {
    tags: [2, 2, 2, 1],
    secrets: [true, true, true, false],
    values: [99, 98, 97, 10],
    queryTag: 1,
    minValue: 5,
  };

  // 1. Evolution side channel: EVERY query generation verified NI, yet ungated trigger leaks!
  console.log("1. Per-generation NI alone is INSUFFICIENT (ungated length trigger `tags.length > 3`):");
  const runLeak = async (trace: typeof sPub[]) => {
    const v = new Vessel(buildReflectiveBlueprint(TRIGGER_LEAK_TOTAL_LEN), {
      preBootGate: createReflectivePreBootGate({ gateTrigger: false }),
      shadowGate: createReflectiveShadowGate(),
    });
    await v.boot();
    try {
      return await runTraceOnVessel(v, trace);
    } finally {
      await v.shutdown();
    }
  };
  const leakA = await runLeak([sPub, sPub]);
  const leakB = await runLeak([sSec4, sPub]);
  console.log(`   - Public-only trace:    outs=${JSON.stringify(leakA.map(x => x.out))} | specs=${JSON.stringify(leakA.map(x => x.specName))}`);
  console.log(`   - Low-eq +3 secrets:    outs=${JSON.stringify(leakB.map(x => x.out))} | specs=${JSON.stringify(leakB.map(x => x.specName))}`);
  console.log("   -> Both Gen 0 and P2 are Dafny-verified NI, yet the evolving system leaked secret count!\n");

  // 2. Dual-protocol gated Vessel: blocks leaking triggers, admits verified NI trigger
  console.log("2. Dual-protocol `preBootGate` (query NI + reflection trigger NI):");
  const runVerified = async (trace: typeof sPub[], printTriggerChecks: boolean) => {
    const v = new Vessel(buildReflectiveBlueprint(TRIGGER_STATIC_NONE), {
      preBootGate: createReflectivePreBootGate({ gateTrigger: true }),
      shadowGate: createReflectiveShadowGate(),
    });
    await v.boot();
    try {
      if (printTriggerChecks) {
        for (const bad of [TRIGGER_LEAK_TOTAL_LEN, TRIGGER_LEAK_SECRET_FREEZE]) {
          const r = await v.runStep<{ stage: string }>(1, { moduleId: "agent", exportName: "proposeTrigger" }, bad).promise;
          console.log(`   - ${bad.id}: ${r.ok ? r.value.stage : r.error} (0 Workers booted)`);
        }
      }
      const ok = await v.runStep<{ stage: string; genId?: number }>(
        1, { moduleId: "agent", exportName: "proposeTrigger" }, TRIGGER_PUBLIC_STARVATION,
      ).promise;
      if (!ok.ok || ok.value.stage !== "committed") throw new Error("Expected verified NI trigger to commit");
      if (printTriggerChecks) console.log(`   - ${TRIGGER_PUBLIC_STARVATION.id}: ${ok.value.stage} gen=${ok.value.genId}`);
      const obs = await runTraceOnVessel(v, trace);
      return { obs, terminalPolicyIndex: getActivePolicyIndex(v) };
    } finally {
      await v.shutdown();
    }
  };

  const multiPub = { tags: [1, 1], secrets: [false, false], values: [10, 25], queryTag: 1, minValue: 5 };
  const multiSec = {
    tags: [9, 1, 1, 1, 8, 1],
    secrets: [true, false, true, true, true, false],
    values: [500, 10, 999, 888, 777, 25],
    queryTag: 1,
    minValue: 5,
  };

  const verA = await runVerified([sPub, multiPub, multiPub], true);
  const verB = await runVerified([sSec4, multiSec, multiSec], false);
  const polA = [...verA.obs.map(x => x.policyIndex), verA.terminalPolicyIndex];
  const polB = [...verB.obs.map(x => x.policyIndex), verB.terminalPolicyIndex];
  console.log(`\n3. Autonomous P0 -> P1 -> P2 evolution across low-equivalent 3-step traces:`);
  console.log(`   - Public-only trace:    outs=${JSON.stringify(verA.obs.map(x => x.out))} | policy-indices=${JSON.stringify(polA)}`);
  console.log(`   - Low-eq +secrets:      outs=${JSON.stringify(verB.obs.map(x => x.out))} | policy-indices=${JSON.stringify(polB)}`);
  console.log("   -> Identical public outputs AND identical policy-index trajectories!");
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
