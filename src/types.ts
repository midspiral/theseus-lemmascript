import type { Contribution, Policy, ProtocolDef } from "./kernel.ts";
import type { Vessel } from "./vessel.ts";

export const EVOLVE_CAP = "cap:evolve";
export const ROOT_CAP = "cap:root";

/** Executable plugin module bundled into a generation (isolated inside a Node Worker Thread). */
export interface ModuleBundle {
  id: string;
  caps: string[];
  /** Inline ESM source code (plain JS or erasable TS when `lang === "ts"`). */
  source?: string;
  /** Alternative: path to a JS or erasable TS module file on disk. */
  filePath?: string;
  /** Inline source language: `"js"` (default) or `"ts"` (erasable TypeScript). */
  lang?: "js" | "ts";
  /** Optional opaque metadata inspected by `preBootGate` (omitted from Worker boot data; readable via `blueprint.get`). */
  meta?: Record<string, unknown>;
}

/** Complete immutable specification of a generation. */
export interface Blueprint {
  modules: ModuleBundle[];
  protocols: ProtocolDef[];
  contributions: Contribution[];
}

export type CallOutcome<T = unknown> =
  | { ok: true; value: T }
  | { ok: false; error: string; aborted?: boolean };

export interface GateResult {
  ok: boolean;
  error?: string;
}

export interface EvolutionOutcome {
  ok: boolean;
  genId?: number;
  stage:
    | "aborted"
    | "rejected_stale"
    | "rejected_caps"
    | "rejected_invalid"
    | "rejected_preboot"
    | "boot_failed"
    | "rejected_shadow"
    | "committed";
  reason?: string;
}

export interface ProtocolInfo {
  id: string;
  owner: string;
  policy: Policy;
  contributors: Contribution[];
}

/** Capability proxy passed as the 2nd argument to every Worker module export. */
export interface CapProxy {
  readonly genId: number;
  readonly sessionId: number;
  readonly shadow: boolean;
  readonly moduleId: string;
  readonly signal: AbortSignal;
  call<T = unknown>(op: string, args?: Record<string, unknown>): Promise<T>;
}

export interface VesselOptions {
  /** Optional JSONL file persisting durable session state cells across restarts. */
  logPath?: string;
  /**
   * Host gate invoked BEFORE spawning any Worker Thread (on Gen 0 in `boot()` AND every
   * candidate in `evolve()`). Runs before untrusted module top-level code ever executes.
   */
  preBootGate?: (
    vessel: Vessel,
    blueprint: Blueprint,
    meta: { genId: number; isBootstrap: boolean; signal: AbortSignal },
  ) => Promise<GateResult>;
  /**
   * Host gate invoked INSIDE the isolated shadow Worker against cloned session cells
   * before atomic commit.
   */
  shadowGate?: (
    vessel: Vessel,
    candidateGenId: number,
    signal: AbortSignal,
  ) => Promise<GateResult>;
  bootTimeoutMs?: number;
  shadowTimeoutMs?: number;
  /** Automatically reclaim drained generations after evolve/step completion (default true). */
  autoReclaim?: boolean;
}
