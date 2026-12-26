# Theseus Tutorial — Using and Understanding `theseus-lemmascript`

**Theseus** is a self-modifying, hot-swappable, open-protocol agent harness built around a **Ship-of-Theseus** architecture: you (or the agent itself) can replace every plugin, invent brand-new extension points that the harness designer never anticipated, and evolve the system live **while keeping active sessions, durable transcripts, and in-flight work unbroken**—all backed by a formally verified control-plane kernel proved in **LemmaScript (Dafny)** and **Quint / TLC**.

This tutorial has two parts:
- **[Part I: Using Theseus](#part-i-using-theseus)** — mental model, quickstart, writing plugins, inventing new open protocols, live hot-swapping, capability safety, rollback, and connecting a real LLM.
- **[Part II: Under the Hood](#part-ii-under-the-hood)** — the 4-layer architecture, how the Dafny-verified microkernel works, how Quint caught a real multi-hop rollback bug, how `lemmascript-quint` drives TLC / `mutate` / live Worker-Thread MBT, and the explicit trust boundary.

---

## Part I: Using Theseus

### 1. The 60-Second Mental Model

Five nouns explain the entire system:

| Concept | What it is | Where it lives |
|---|---|---|
| **Keel** | The tiny, immutable, Dafny-verified control plane (`keel.ts` + `protocols.ts`). Knows **zero** LLM/agent concepts. | Host process |
| **Voyage Log & State Cells** | Durable append-only event log + serializable per-session key-value cells (transcripts, memory). Survives every hot-swap and rollback. | Host process (`DurableVoyageLog`) |
| **Generation** | An immutable snapshot of `(modules, open protocols, contributions)` running inside its own isolated Node Worker Thread. **Gen 0** is the permanent **Bootstrap Keel** (never terminated). | Isolated Worker Thread |
| **Open Protocol** | A first-class extension point minted by *any* user-space plugin (e.g. `proto:tool`, `proto:turn-hook`, or one you invent mid-session like `proto:compactor-strategy`) with a merge policy and optional capability gate. | Generation blueprint |
| **Pinned Step (RCU)** | An in-flight agent turn pinned to the generation it started on. New turns immediately use newly committed generations while old turns finish cleanly on theirs—no cascading session resets. | Host + Worker RPC |

### 2. Prerequisites & Quickstart

You need **Node ≥ 24** (runs erasable TypeScript natively—no build step), **Dafny 4.11+**, **Quint 0.32+**, and built sibling checkouts of `../LemmaScript` and `../lemmascript-quint`.

Run the interactive end-to-end walkthrough first:

```sh
cd theseus-lemmascript
npm run demo
```

You'll watch a live agent session:
1. Start on **Gen 0** with a durable transcript and run a tool (`read_note`).
2. **Invent a brand-new protocol** (`proto:compactor-strategy`) mid-session, shadow-test it in an isolated Worker Thread without touching live state, and atomically commit **Gen 1** while keeping the session transcript intact.
3. Attempt **privilege escalation** (`cap:fs-write`) and get rejected synchronously by the verified kernel before any Worker spawns.
4. Propose an **infinite-loop plugin** (`while (true) {}`), have shadow testing time out and hard-reclaim its Worker isolate via `worker.terminate()`, leaving **Gen 1** untouched.
5. Keep a slow tool call pinned to **Gen 1** across two concurrent upgrades (`Gen 1 → Gen 3 → Gen 4`) while a second session runs immediately on **Gen 4**, reclaim **Gen 1** the instant the slow call completes, and perform a **multi-hop rollback** (`Gen 4 → Gen 3 → Gen 0`) back to the Bootstrap Keel.

Run the entire verification and test suite (`typecheck` + 79 Dafny VCs + `gen-check` + Quint simulation + 72 live MBT traces + 4 e2e tests + demo):

```sh
npm run verify
```

---

### 3. Booting a Vessel and Running Turns

A `Vessel` is the host control plane. You pass it a **Generation-0 blueprint** (plain serializable data—no live closures!), boot Gen 0's Worker Thread, and run pinned steps against symbolic exports (`{ moduleId, exportName }`):

```ts
import { Vessel } from "./src/runtime/vessel.ts";
import { createBootstrapBlueprint } from "./src/plugins/blueprints.ts";

const bp0 = createBootstrapBlueprint(); // loads core-agent, mock-llm, basic-tools, self-mod
const vessel = new Vessel(bp0, {
  initialNotes: { "mission.md": "Keep the live session alive across upgrades." },
  shadowRunner: async (v, candidateGenId) => {
    // Speculative smoke test run inside an isolated shadow Worker + cloned state cells
    const res = await v.invokeInGeneration(
      candidateGenId,
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "shadow-health-check" },
      500,
    );
    return res.ok ? { ok: true } : { ok: false, error: res.error };
  },
  shadowTimeoutMs: 500,
});

await vessel.boot();

// Run a turn in Session 1, RCU-pinned to the current active generation (Gen 0)
const { step, promise } = vessel.launchPinnedStep(
  1,
  { moduleId: "core-agent", exportName: "runTurn" },
  { sessionId: 1, userMessage: "read mission.md" },
);
const outcome = await promise;
console.log(`Ran on Gen ${step.genId}:`, outcome);

await vessel.shutdown();
```

Notice what happens if you read durable session state afterwards:

```ts
const transcript = vessel.log.readCell(1, "transcript");
```

That transcript lives in `DurableVoyageLog` (optionally backed by a JSONL file via `{ logPath: "./voyage.jsonl" }`), **not** inside any plugin Worker's memory.

---

### 4. Writing a Plugin (Symbolic Exports + Capability Proxy)

Plugins run inside an isolated Worker Thread and export plain `async` functions of the shape:

```ts
import type { PluginCapProxy } from "../runtime/types.ts";

export async function myTool(payload: { query: string }, cap: PluginCapProxy) {
  // Check cooperative abort signal during long-running work
  if (cap.signal.aborted) throw new Error("aborted");

  // Every external or host action passes through `cap.call(op, args)`
  const note = await cap.call<string | null>("note.read", { path: payload.query });
  return { query: payload.query, note, servedByGen: cap.genId };
}
```

#### Available Host Capabilities (`cap.call(op, args)`)

Every call is authorized by the host using the Dafny-verified `canAuthorize(moduleCaps, requiredCap)`:

| Operation | Required Cap | Shadow Mode Behavior | Purpose |
|---|---|---|---|
| `cell.get` | `cap:state-read` | Reads cloned shadow cells | Read durable session state cell |
| `cell.set` | `cap:state-write` | Writes cloned shadow cells only | Persist serializable session state |
| `note.read` | `cap:fs-read` | Allowed (read-only) | Read from host note store |
| `note.write` | `cap:fs-write` | **Blocked** | Write to host note store |
| `protocol.list` | *(public)* | Allowed | Introspect all live open protocols & contributors |
| `protocol.resolve` | *(public)* | Allowed | Get priority-ordered contributors for a protocol |
| `protocol.invoke` | *(public)* | Dispatches inside shadow Worker | Call a protocol contributor in the pinned generation |
| `evolve.propose` | `cap:propose-gen` | **Blocked** (no nested evolution) | Propose, shadow-test, and commit a new generation |

**Golden rule for hot-swappability:** Never store live JS closures inside durable state cells or protocol registrations. Contributions always store a **symbolic reference**:

```ts
{
  id: "my_tool",
  protocolId: "proto:tool",
  owner: "my-plugin",
  priority: 50,
  target: { moduleId: "my-plugin", version: 1, exportName: "myTool" },
}
```

---

### 5. Extending Beyond the Designer's Ideas: Minting a New Open Protocol

In Generation 0, `core-agent` mints only three open protocols:
- `proto:llm` (`policy: "unique"`) — at most 1 active LLM provider
- `proto:tool` (`policy: "keyed-map"`) — callable agent tools
- `proto:turn-hook` (`policy: "handler-stack"`) — middleware hooks run in priority-descending order before every turn

The verified microkernel doesn't know what any of these mean—and **neither Gen 0 nor the kernel has any concept of context compaction, budgets, critics, or approval gates**.

To invent a brand-new concept live at runtime, a plugin (or the agent itself via `self-mod`) proposes a new `GenerationBlueprint` that:
1. Adds a new module `compactor-host` (inline ESM `source` or `filePath`),
2. **Mints a brand-new protocol** `{ id: "proto:compactor-strategy", owner: "compactor-host", policy: "priority-chain", requiredCap: "" }`,
3. Contributes `compactor-host.onTurn` to `proto:turn-hook` (so `core-agent` calls it automatically), and
4. Adds a second plugin `keep-last-n` contributing to `proto:compactor-strategy`!

```ts
import {
  BOOTSTRAP_AGENT_CAPS,
  buildCompactorEvolution,
} from "./src/plugins/blueprints.ts";

const bp1 = buildCompactorEvolution(bp0, 3);
const res = await vessel.proposeAndEvolve({
  proposerCaps: new Set(BOOTSTRAP_AGENT_CAPS),
  blueprint: bp1,
});
// -> { ok: true, genId: 1, stage: "committed" }
```

Immediately afterwards:
- `vessel.introspectProtocols()` lists `proto:compactor-strategy (priority-chain)` alongside Gen 0's protocols, so future plugins (or the agent) can discover and contribute additional compaction strategies at different priorities!
- Any in-flight turn that started on Gen 0 finishes on Gen 0; the very next turn runs on Gen 1 against the **exact same durable transcript**, now compacted by the new protocol.
- To cleanly uninstall `compactor-host` later without hand-written cleanup closures, call `retractOwnerFromBlueprint(bp1, "compactor-host")` (which calls the Dafny-verified `retractOwnerProtocols` and `retractOwnerContributions`).

---

### 6. Capability Safety, Fault Isolation & Rollback

- **No privilege escalation:** A non-root proposer holding `BOOTSTRAP_AGENT_CAPS` (`state-read`, `state-write`, `fs-read`, `propose-gen`) can **never** propose a module with `cap:fs-write` or `cap:root`. `proposeAndEvolve` rejects it synchronously (`stage: "rejected_caps"`) before allocating a generation or spawning a Worker.
- **Shadow isolation & hard timeouts:** If a newly proposed plugin throws or hangs in `while (true) {}`, `shadowRunner` fails or hits `shadowTimeoutMs`, `Vessel` aborts the swap, calls `worker.terminate()` to hard-kill the isolate, and leaves the live generation untouched.
- **Instant unbrickable rollback:** At any idle moment when `activeGenId !== 0`, calling `vessel.rollbackGeneration()` atomically reverts to `rollbackGenId` (the previous live generation, or automatically falling back to the permanent **Bootstrap Keel Gen 0** if intermediate generations were already reclaimed).

---

### 7. Swapping In a Real LLM Provider

Because the LLM itself is just a `proto:llm` contributor, switching from the deterministic `mock-llm` to an OpenAI-compatible API takes one option (or a live generation swap replacing the `default-llm` contribution!):

```ts
// Requires OPENAI_API_KEY (and optional OPENAI_BASE_URL, OPENAI_MODEL)
const bp = createBootstrapBlueprint({ useApiLlm: true });
```

See [`src/plugins/api-llm.ts`](src/plugins/api-llm.ts)—it honors `cap.signal` so aborting a pinned step cancels the in-flight HTTP `fetch` request cooperatively.

---

## Part II: Under the Hood

### 1. The 4-Layer Architecture

```text
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 4: User-Space Plugins (`src/plugins/`)                            │
│   core-agent, mock-llm / api-llm, basic-tools, self-mod, LLM-authored   │
│   modules — run inside isolated Node Worker Threads (1 V8 heap / gen)   │
└───────────────────────────────┬─────────────────────────────────────────┘
                                │ Symbolic RPC + serializable HostCapCall
┌───────────────────────────────▼─────────────────────────────────────────┐
│ Layer 3: Thin Host Control Plane (`src/runtime/`)                       │
│   vessel.ts (boundary guards + cap membrane)                            │
│   worker-driver.ts / worker-entry.mjs (isolate pool + worker.terminate) │
│   log.ts (DurableVoyageLog + shadow-cloned State Cells)                 │
└───────────────────────────────┬─────────────────────────────────────────┘
                                │ Direct calls to verified pure functions
┌───────────────────────────────▼─────────────────────────────────────────┐
│ Layer 1: LemmaScript-Verified Kernel (`src/kernel/*.ts` -> Dafny)       │
│   keel.ts (30 VCs)      — swap guards, RCU pin guard, rollback anchor   │
│   protocols.ts (49 VCs) — capability attenuation, retraction, perm sort │
└───────────────────────────────┬─────────────────────────────────────────┘
                                │ `lemmascript-quint check` (zero duplication)
┌───────────────────────────────▼─────────────────────────────────────────┐
│ Layer 2: Multi-Actor Concurrency (`specs/keel.qnt` -> TLC + mutate+MBT) │
│   575,296 distinct TLC states, 2 negative controls, 11 killed mutations │
│   runQuintMBT replays 72 live traces against Vessel & real Workers      │
└─────────────────────────────────────────────────────────────────────────┘
```

#### Why the Kernel Splits Into Two Pure TypeScript Files

1. **[`src/kernel/protocols.ts`](src/kernel/protocols.ts)** holds the **unbounded open-protocol algebra** proved in Dafny (`proofs/src/kernel/protocols.dfy`, **49 VCs**):
   - Uses LemmaScript's Dafny-only `perm(a, b)` (multiset equality) to prove that `resolvePriorityChain` returns an exact descending-priority permutation of all matching contributions, and companion Dafny laws prove:
     - `Lemma_RetractExactAfterAdd`: adding a contribution owned by `owner` and calling `retractOwnerContributions(..., owner)` yields the **exact original sequence** (temporal composability by relational ownership, zero undo closures).
     - `Lemma_PermPreservesProtocolCount`: protocol contribution counts are invariant under arbitrary reorderings (`Perm(a, b)`).
   - `generationWellFormed(mods, protos, contribs)` verifies unique module/protocol IDs, existing protocol owners, capability authorization (`hasCapability`), exact `(target.moduleId, target.version)` matches, and `"unique"` cardinality `<= 1`—all *before* a single line of live traffic flips.
   - `attenuateCaps` and `generationCapsSafe` prove monotone non-escalation (`granted ⊆ proposerCaps` and `rootCap ∉ granted`).

2. **[`src/kernel/keel.ts`](src/kernel/keel.ts)** holds the **generational swap, rollback, and RCU pinning guards** proved in Dafny (`proofs/src/kernel/keel.dfy`, **30 VCs**) **AND** strictly lowered by `lemmascript-quint` into [`src/kernel/keel.contracts.qnt`](src/kernel/keel.contracts.qnt):
   - Avoids `null`/`undefined` (uses discriminated union `SwapPhase = Idle | Staged | Shadow` and `-1` sentinel for `parentId`/`rollbackGenId`), so `lemmascript-quint` emits every type, structural list fold (`countPinnedSteps`, `countSessionSteps`, `markStepAborting`), `*_ensures` predicate, and nondeterministic `*_valid` oracle with zero omitted functions.

---

### 2. Case Study: The Real Multi-Hop Rollback Bug Quint Caught in 34ms

Originally, `canTerminateGeneration` only protected `activeGenId` and `activeGen.parentId` (the immediate 1-step rollback target), assuming rolling back one step was always safe.

Within **34 milliseconds** (trace #4), Quint produced a 22-state counterexample violating `UnbrickableRollbackInv`:
1. Commit `Gen 0 → Gen 1 → Gen 2` (`active = 2`, parent = `1`; `Gen 1`'s parent = `0`).
2. Because `active = 2` and its immediate parent was `1`, `terminateGeneration` **legally terminated `Gen 0`**.
3. Roll back `Gen 2 → Gen 1`. Now `active = 1`, whose parent `Gen 0` was already terminated—**bricking any further rollback**!

#### The Verified Fix (Bootstrap Keel + `nextRollbackAnchor`)
1. **Gen 0 (the Bootstrap Keel) is never terminated:** `canTerminateGeneration` enforces **six** simultaneous guards:
   ```ts
   !g.terminated &&
   g.genId !== 0 &&
   g.genId !== activeGenId &&
   g.genId !== rollbackGenId &&
   (swap.tag === "idle" || swap.candidateId !== g.genId) &&
   countPinnedSteps(steps, g.genId) === 0
   ```
2. **Explicit `rollbackGenId` anchor + verified fallback:** On commit (`old → new`), `rollbackGenId` becomes `old`. On rollback onto `newActive`, `nextRollbackAnchor(newActive, parentAlive)` selects `newActive.parentId` if still alive, or automatically falls back to **`0` (the permanent Bootstrap Keel)** if intermediate ancestors were already reclaimed (and `-1` once at Gen 0).

Intermediate generations (`Gen 1`, `Gen 2`, …) are still cleanly reclaimed once drained, yet multi-hop rollback can **never** brick—proved exhaustively by TLC across all **575,296 distinct reachable states** (`3,174,025` generated, depth 25, 0 violations).

---

### 3. How `lemmascript-quint` Bridges Proofs to the Live Runtime

1. **Contract Emission (`lemmascript-quint check src/kernel/keel.ts`):**
   Reads LemmaScript's Typed IR (`lsc info --typed --bodies`) and generates `src/kernel/keel.contracts.qnt`. For every boolean guard (like `canTerminateGeneration`), it synthesizes a nondeterministic oracle `canTerminateGeneration_valid(...)` returning the `Set[bool]` of all values allowed by the `//@ ensures` contract.
2. **Exhaustive Model Checking (`npm run verify:tlc`):**
   `specs/keel.qnt` models 2 concurrent sessions, up to 4 generations, nondeterministic proposer/requested capability profiles (including horizontal and root escalation attempts), shadow testing, aborts, multi-hop rollbacks, cooperative step aborts, and RCU reclamation. Two negative controls (`keel_bug_no_rcu.qnt` and `keel_bug_escalation.qnt`) confirm TLC catches bugs when the RCU pin guard or capability guard is dropped.
3. **Contract Adequacy / Mutation Testing (`npm run verify:mutate`):**
   `lemmascript-quint mutate` automatically drops each `//@ ensures` clause—and splits top-level `&&` conjunctions into individual sub-conjuncts—and checks whether `KeelSafety` catches the weakened contract. Every single one of `canTerminateGeneration`'s structural guards (`g.genId !== 0`, `activeGenId`, `rollbackGenId`, `swap.candidateId`, `countPinnedSteps === 0`) is killed with a 10–20 state counterexample.
4. **Live Model-Based Testing (`tests/keel_mbt.spec.ts`):**
   `runQuintMBT` generates adversarial Quint traces and replays every action step-by-step against the **real `Vessel` class**, comparing canonical projections of `{ gens, nextGenId, activeGenId, rollbackGenId, swap, steps, nextStepId, logLen }` after every single step:
   - **60 control-plane traces (1,290 steps):** verifies 100% coverage of all 10 actions.
   - **12 real Worker-Thread traces (228 steps):** actually spawns Node Worker Threads on `stageGeneration`, executes live RPC calls on `startStep`, and asserts `workers.isAlive(gid) === false` after `terminateGeneration`.

---

### 4. How the Worker-Thread Runtime Shell Works

1. **Isolate Lifecycle (`src/runtime/worker-driver.ts` + `src/runtime/worker-entry.mjs`):**
   - Each generation boots a fresh `new Worker(worker-entry.mjs, { workerData: { genId, isShadow, modules } })`.
   - File-backed modules load via `import(pathToFileURL(filePath).href + "?gen=...&v=...")`; dynamically self-authored modules load directly in-memory via `data:text/javascript;base64,...` inside the Worker's V8 isolate (zero temp files, zero shared closures with the host).
   - Every invocation gets a dedicated `AbortController` wired to `WorkerAbortMsg` so `vessel.abortStep(stepId)` triggers `cap.signal` inside the Worker.
   - `terminateGeneration(genId)` calls `await worker.terminate()`, which hard-kills the Worker isolate even if user code is stuck in a synchronous `while (true) {}` loop or leaked `setInterval` timers.
2. **Host Capability Membrane (`Vessel.handleCapCall` in `src/runtime/vessel.ts`):**
   - Plugins cannot touch `DurableVoyageLog` or `notes` directly. They post `{ type: "cap_req", req: { callId, moduleId, op, args } }` over the Worker's `MessagePort`.
   - `Vessel` looks up `moduleId` in `genId`'s immutable blueprint, runs the Dafny-verified `canAuthorize(callerCaps, requiredCap)`, enforces `isShadow` restrictions (redirecting `cell.get`/`cell.set` to `shadowCells.get(genId)` and blocking `note.write` and `evolve.propose`), and posts back `{ type: "cap_res", res }`.
   - Crucially, `protocol.invoke` resolves against the **caller's pinned `genId`**, guaranteeing an in-flight turn on Gen 1 never sees a half-upgraded mix of Gen 1 and Gen 2 plugins.

---

### 5. Explicit Trust Boundary

Being honest about what is proved vs. trusted is half the value of verification:

- **Formally proved (unbounded Dafny, 79 VCs, 0 `assume`):** Capability attenuation & non-escalation (`attenuateCaps`, `canProposeCaps`, `generationCapsSafe`), exact owner-keyed retraction (`retractOwnerContributions`, `Lemma_RetractExactAfterAdd`), permutation-preserving priority resolution (`resolvePriorityChain`, `Lemma_PermPreservesProtocolCount`), referential `generationWellFormed`, and all swap / rollback / RCU guard specifications in `keel.ts`.
- **Exhaustively model-checked (TLC, 575,296 states):** Multi-actor concurrent safety across staging, shadow testing, commits, aborts, multi-hop rollbacks, and RCU worker reclamation (within `MAX_GENS = 4`, `MAX_STEPS = 3`, 2 sessions).
- **Empirically tested (live MBT & e2e):** Bit-for-bit conformance of `Vessel` + real Node Worker Threads to `specs/keel.qnt`, shadow isolation, and the end-to-end self-evolution scenarios.
- **Trusted Computing Base (not formally verified):**
  - **Node.js Worker-Thread / V8 sandbox boundary:** Worker Threads separate heaps and allow hard `worker.terminate()`, *not* adversarial OS-level confinement against malicious code importing `node:fs` or `node:child_process`. For untrusted third-party or adversarial LLM code, harden Layer 4 with Node's `--permission` model, a custom `module.registerHooks` import filter, OS subprocesses, or Wasm components—without changing a single line of the verified kernel.
  - **External I/O & LLM APIs:** Disk durability of JSONL appends (`DurableVoyageLog`) and external network responses (`src/plugins/api-llm.ts`).

---

### 6. Command Reference

| Command | What it runs |
|---|---|
| `npm run typecheck` | Strict `tsc --noEmit` across kernel, runtime, plugins, tests, demo |
| `npm run verify:dafny` | `lsc gen-check` (additions-only) + `dafny verify` on `keel.dfy` (30 VCs) & `protocols.dfy` (49 VCs) |
| `npm run verify:quint` | `lemmascript-quint check` + `quint typecheck` + Quint TS simulation + 2 negative controls |
| `npm run verify:tlc` | Exhaustive TLC model checking (575k distinct states + 2 negative controls) |
| `npm run verify:mutate` | `lemmascript-quint mutate` contract adequacy check on `keel.ts` |
| `npm run test:mbt` | Live `runQuintMBT` against `Vessel` (60 traces) + real Node Worker Threads (12 traces) |
| `npm run test:e2e` | End-to-end Worker-Thread self-evolution, escalation, crash/hang, and RCU rollback tests |
| `npm run demo` | Runnable walkthrough of all 5 Ship-of-Theseus capabilities |
| `npm run verify` | Runs `typecheck`, `dafny`, `quint`, `mbt`, `e2e`, and `demo` in one shot |
