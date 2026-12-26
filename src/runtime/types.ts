import type { Contribution, MergePolicy, ProtocolDef } from "../kernel/protocols.ts";

/** Executable plugin module bundled into a generation (no shared heap, no raw closures). */
export interface ModuleBundle {
  id: string;
  version: number;
  caps: string[];
  /**
   * Either a file URL / path to load inside the generation's Worker Thread,
   * or inline ESM source code (`source`) for dynamically self-authored plugins.
   */
  filePath?: string;
  source?: string;
}

/** Complete immutable specification of a generation. */
export interface GenerationBlueprint {
  modules: ModuleBundle[];
  protocols: ProtocolDef[];
  contributions: Contribution[];
}

/** Result of invoking a symbolic export `{ moduleId, version, exportName }` inside an isolated Worker. */
export interface SymbolicCallResult<T = unknown> {
  ok: true;
  value: T;
}

export interface SymbolicCallError {
  ok: false;
  error: string;
  aborted?: boolean;
}

export type SymbolicCallOutcome<T = unknown> = SymbolicCallResult<T> | SymbolicCallError;

/** Host-provided durable/external capability call requested by a plugin Worker over MessagePort. */
export interface HostCapCall {
  callId: number;
  /** The Worker invocation ID originating this capability call (used for immediate tree fencing). */
  invokeId: number;
  /** The module inside the worker claiming to invoke this capability. */
  moduleId: string;
  /** Operation name: "cell.get" | "cell.set" | "protocol.list" | "protocol.resolve" | "protocol.invoke" | "blueprint.get" | "note.read" | "note.write" | "evolve.propose" */
  op: string;
  args: Record<string, unknown>;
}

export interface HostCapReply {
  callId: number;
  ok: boolean;
  value?: unknown;
  error?: string;
}

export interface WorkerInvokeMsg {
  type: "invoke";
  invokeId: number;
  moduleId: string;
  exportName: string;
  payload: unknown;
  sessionId: number;
  genId: number;
  isShadow: boolean;
}

export interface WorkerAbortMsg {
  type: "abort";
  invokeId: number;
}

export interface WorkerInvokeResultMsg {
  type: "result";
  invokeId: number;
  ok: boolean;
  value?: unknown;
  error?: string;
  aborted?: boolean;
}

export interface WorkerCapReqMsg {
  type: "cap_req";
  req: HostCapCall;
}

export interface WorkerCapResMsg {
  type: "cap_res";
  res: HostCapReply;
}

export interface WorkerReadyMsg {
  type: "ready";
  ok: boolean;
  error?: string;
}

export type HostToWorkerMsg = WorkerInvokeMsg | WorkerAbortMsg | WorkerCapResMsg;
export type WorkerToHostMsg = WorkerReadyMsg | WorkerInvokeResultMsg | WorkerCapReqMsg;

/** Durable append-only voyage event (persists across every generation swap & rollback). */
export interface VoyageEvent {
  seq: number;
  ts: number;
  kind:
    | "gen_staged"
    | "gen_shadow_passed"
    | "gen_committed"
    | "gen_aborted"
    | "gen_rolled_back"
    | "gen_reclaiming"
    | "gen_terminated"
    | "step_started"
    | "step_finished"
    | "turn_recorded"
    | "cell_written";
  genId?: number;
  sessionId?: number;
  detail?: Record<string, unknown>;
}

/** A single tool invocation requested by a `proto:llm` provider. */
export interface ToolCallRequest {
  id?: string;
  toolName: string;
  toolArgs?: Record<string, unknown>;
}

/** Chat message stored in durable session transcript state cells. */
export interface ChatMessage {
  role: "user" | "assistant" | "tool";
  content: string;
  toolName?: string;
  /** OpenAI `tool_call_id` linking a `role: "tool"` result to its preceding `assistant.toolCalls` entry. */
  toolCallId?: string;
  /** Present on `role: "assistant"` messages requesting one or more tool calls. */
  toolCalls?: ToolCallRequest[];
  genId: number;
}

/** Response returned by a `proto:llm` provider export. */
export interface LlmDecision {
  kind: "reply" | "tool_call";
  text?: string;
  toolName?: string;
  toolArgs?: Record<string, unknown>;
  toolCallId?: string;
  /** Multiple simultaneous tool calls (native OpenAI `tool_calls`). */
  toolCalls?: ToolCallRequest[];
}

/** Declarative view of a live protocol exposed for agent self-introspection. */
export interface ProtocolIntrospection {
  id: string;
  owner: string;
  policy: MergePolicy;
  requiredCap: string;
  contributors: Array<{
    id: string;
    owner: string;
    priority: number;
    target: { moduleId: string; version: number; exportName: string };
  }>;
}

/** Capability proxy passed as the 2nd argument to every symbolic plugin export inside a Worker. */
export interface PluginCapProxy {
  readonly genId: number;
  readonly sessionId: number;
  readonly isShadow: boolean;
  readonly moduleId: string;
  readonly signal: AbortSignal;
  call<T = unknown>(op: string, args?: Record<string, unknown>): Promise<T>;
}
