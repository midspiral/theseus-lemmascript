# Theseus Tutorial — Using and Understanding `theseus-lemmascript`

**Theseus** is a self-modifying, hot-swappable, open-protocol agent harness built around a **Ship-of-Theseus** architecture: you (or the agent itself) can replace every plugin, invent brand-new extension points that the harness designer never anticipated, and evolve the system live **while keeping active sessions, durable transcripts, and in-flight work unbroken**—all backed by a formally verified control-plane kernel proved in **LemmaScript (Dafny)** and **Quint / TLC**.

This tutorial has two parts:
- **[Part I: Using Theseus](#part-i-using-theseus)** — mental model, quickstart, writing plugins, inventing/replacing/retracting open protocols through the agent loop, capability safety, rollback, and connecting a real LLM.
- **[Part II: Under the Hood](#part-ii-under-the-hood)** — the 4-layer architecture, how the Dafny-verified microkernel works, the real concurrency bugs caught by Quint & review (multi-hop rollback, split-phase async reclamation, same-session exclusion, stale proposals, and invocation-lifetime effect authorization), how `lemmascript-quint` drives TLC / `mutate` / live nested-Worker MBT, and the explicit trust boundary.

For the full chronological story of the counterexamples and design lessons behind the verification boundary, see **[RETROSPECTIVE.md](RETROSPECTIVE.md)**.

---

## Part I: Using Theseus

### 1. The 60-Second Mental Model

Five nouns explain the entire system:

| Concept | What it is | Where it lives |
|---|---|---|
| **Keel** | The tiny, immutable, Dafny-verified control plane (`keel.ts` + `protocols.ts`). Knows **zero** LLM/agent concepts. | Host process |
| **Voyage Log & State Cells** | Durable append-only event log + serializable per-session key-value cells (transcripts, memory). Survives every hot-swap and rollback. | Host process (`DurableVoyageLog`) |
| **Generation** | An immutable snapshot of `(modules, open protocols, contributions)` running inside its own isolated Node Worker Thread. **Gen 0** is the permanent **Bootstrap Keel** (never reclaimed or terminated). | Isolated Worker Thread |
| **Open Protocol** | A first-class extension point minted by *any* user-space plugin (e.g. `proto:tool`, `proto:turn-hook`, or one the agent invents mid-session like `proto:compactor-strategy`) with a merge policy and optional capability gate. | Generation blueprint |
| **Pinned Step (RCU)** | An in-flight agent turn pinned to the generation it started on. Same-session turns serialize FIFO across generation swaps while unrelated sessions execute concurrently on newly committed generations—no lost transcripts and no cascading session resets. | Host + Worker RPC |

### 2. Prerequisites & Quickstart

- **To run the demo and all 32 end-to-end & control-plane tests (`npm run demo`, `npm run test:e2e`):** you need **only Node ≥ 24** (runs erasable TypeScript natively—no `npm install`, no API key, and no formal verification tools required).
- **To run the full formal verification stack (`npm run verify`, `npm run verify:tlc`, `npm run verify:mutate`):** you also need **Dafny 4.11+**, **Quint 0.32+**, Java 21 (for TLC), and built sibling checkouts of `../LemmaScript` and `../lemmascript-quint`.

Run the end-to-end walkthrough first:

```sh
cd theseus-lemmascript
npm run demo
```

You'll watch a live agent session:
1. Start on **Gen 0** with ordinary turns building up a durable transcript (`read_note` + conversation turns).
2. **Autonomously self-evolve through the ordinary agent loop** (zero host-side blueprint construction): on Turn 4 when context reaches 8 messages, the agent introspects its live protocols, authors `compactor-host` + `keep-last-n`, **mints `proto:compactor-strategy`**, shadow-tests it against cloned prior turns without mutating live state, and commits **Gen 1**; then replaces the strategy with `keyword-compactor` (**Gen 2**); then cleanly retracts `compactor-host` and its protocol (**Gen 3**) using Dafny-verified relational retraction.
3. Attempt **privilege escalation** (`cap:fs-write`) and get rejected synchronously by the verified kernel before any Worker spawns.
4. Propose an **infinite-loop plugin** (`while (true) {}`), have shadow execution time out and hard-reclaim its Worker isolate via `worker.terminate()`, leaving the active generation untouched.
5. Hold a step deterministically pinned to an older generation across two concurrent upgrades while a second session runs immediately on the newest generation, reclaim the older generation the instant the pinned step completes, and perform a **multi-hop rollback** all the way back to the Bootstrap Keel (**Gen 0**).

Run the entire verification and test suite (`typecheck` + 117 Dafny VCs + `gen-check` + Quint simulation + 8 negative controls + 116 live MBT traces + 32 e2e & regression tests + demo):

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
    // Host shadow gate: ALWAYS runs (agent-supplied shadowCheck supplements it, never bypasses it)
    const res = await v.invokeInGeneration(
      candidateGenId,
      1,
      { moduleId: "core-agent", exportName: "runTurn" },
      { sessionId: 1, userMessage: "shadow-health-check" },
      1000,
    );
    return res.ok ? { ok: true } : { ok: false, error: res.error };
  },
  shadowTimeoutMs: 1000, // shadow execution timeout (separate from bootTimeoutMs, default 5000ms)
  bootTimeoutMs: 5000,
});

await vessel.boot();

// Run a turn in Session 1, RCU-pinned to the current active generation (Gen 0).
// Overlapping turns in the same session queue FIFO; unrelated sessions run concurrently.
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

  // `cap.isShadow` reflects the live invocation mode (flips to `false` immediately after promotion)
  const note = await cap.call<string | null>("note.read", { path: payload.query });
  return { query: payload.query, note, servedByGen: cap.genId, isShadow: cap.isShadow };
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
| `blueprint.get` | `cap:propose-gen` | Allowed | Read current generation's blueprint so user space can author patches |
| `evolve.propose` | `cap:propose-gen` | **Blocked** (no nested evolution) | Propose, shadow-test, and commit a new generation (bound to caller's `baseGenId`) |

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

Contribution keys `(protocolId, id)` must be unique (proved and enforced by `uniqueContributionIds` inside `generationWellFormed`).

---

### 5. Extending Beyond the Designer's Ideas: Agent-Driven Open Protocols

In Generation 0, `core-agent` mints only three open protocols:
- `proto:llm` (`policy: "unique"`) — at most 1 active LLM provider
- `proto:tool` (`policy: "keyed-map"`) — callable agent tools
- `proto:turn-hook` (`policy: "handler-stack"`) — middleware hooks run in priority-descending order before every turn

The verified microkernel doesn't know what any of these mean—and **neither Gen 0 nor the kernel has any concept of context compaction, budgets, critics, or approval gates**.

Through the ordinary `core-agent` turn loop, `self-mod`'s `propose_evolution` tool lets the agent read its current blueprint via `blueprint.get` and apply a declarative `patch` (`addModules`, `addProtocols`, `addContributions`, `removeModuleIds`, `removeContributions`, `retractOwner`) plus a `shadowCheck` replayed against the live session's cloned previous turns:

```ts
// Direct ordinary agent turn (zero host-side blueprint construction!):
await vessel.launchPinnedStep(
  1,
  { moduleId: "core-agent", exportName: "runTurn" },
  { sessionId: 1, userMessage: "evolve:compactor" },
).promise;
// -> Active generation is now 1, with `proto:compactor-strategy` live!

// Replace only the strategy on the agent's own protocol (Gen 1 -> Gen 2):
await vessel.launchPinnedStep(
  1,
  { moduleId: "core-agent", exportName: "runTurn" },
  { sessionId: 1, userMessage: "replace compactor with keyword-preserving strategy" },
).promise;

// Cleanly retract `compactor-host` and its protocol via Dafny-verified retraction (Gen 2 -> Gen 3):
await vessel.launchPinnedStep(
  1,
  { moduleId: "core-agent", exportName: "runTurn" },
  { sessionId: 1, userMessage: "retract compactor" },
).promise;
```

You can also invoke `vessel.proposeAndEvolve({ proposerCaps, blueprint, shadowTest })` programmatically from host code (e.g., with `buildCompactorEvolution` or `retractOwnerFromBlueprint` from [`src/plugins/blueprints.ts`](src/plugins/blueprints.ts)).

---

### 6. Capability Safety, Stale-Proposal Rejection, Fault Isolation & Rollback

- **No privilege escalation:** A non-root proposer holding `BOOTSTRAP_AGENT_CAPS` (`state-read`, `state-write`, `fs-read`, `propose-gen`) can **never** propose a module with `cap:fs-write` or `cap:root`. `proposeAndEvolve` rejects it synchronously (`stage: "rejected_caps"`) before staging or spawning a Worker.
- **No stale resurrection after rollback:** `evolve.propose` binds every proposal to the proposing Worker's authenticated `genId` (`baseGenId`). If a rollback or concurrent commit changes `activeGenId` while an older turn is still pinned, verified `canStageGeneration` rejects the stale proposal (`stage: "rejected_stale"`) rather than resurrecting rolled-back plugins.
- **Host shadow gates cannot be bypassed:** Each verifier (`shadowRunner`, `shadowTest`, `shadowCheck`) runs against its own fresh clone of live session cells. Agent-supplied `shadowCheck` supplements host `shadowRunner` and can never disable it. If any shadow verifier fails or throws, `Vessel` aborts the swap, hard-terminates the candidate Worker via `worker.terminate()`, and leaves `swap` back in `"idle"`.
- **Instant unbrickable rollback (even during async reclamation):** Calling `vessel.rollbackGeneration()` when `activeGenId !== 0` atomically reverts to `rollbackGenId`. Because `terminateGeneration(gid)` synchronously marks `reclaiming = true` *before* `await worker.terminate()`, any overlapping rollback excludes `reclaiming` parents (`canUseAsRollbackAnchor`) and safely falls back to the permanent **Bootstrap Keel Gen 0**.

---

### 7. Swapping In a Real LLM Provider (With OpenAI Tool Calling)

Because the LLM itself is just a `proto:llm` contributor, switching from `mock-llm` to an OpenAI-compatible API takes one option (or a live generation swap replacing `default-llm`). All model and provider choices live in `.env` (see [`.env.example`](.env.example)):

```sh
cp .env.example .env   # set OPENAI_API_KEY, OPENAI_MODEL, and optional OPENAI_REASONING_EFFORT / OPENAI_BASE_URL
npm run chat           # interactive live REPL (`node --env-file=.env demo/chat.ts`)
```

Or programmatically:

```ts
const bp = createBootstrapBlueprint({ useApiLlm: true });
```

See [`src/plugins/api-llm.ts`](src/plugins/api-llm.ts): it dynamically advertises all live `proto:tool` contributors as OpenAI function tools (`buildOpenAiTools`), parses multi-tool `tool_calls` into native OpenAI tool-call rounds (`parseOpenAiDecision`), fast-acks shadow probes unless `THESEUS_SHADOW_USE_API=1`, and honors `cap.signal` so aborting a pinned step (including pressing `Ctrl+C` in `demo/chat.ts`) cancels the in-flight `fetch` cooperatively.

> **Security note for `npm run chat`:** Generated plugin JavaScript executes locally inside Node.js Worker Threads, and **Node Worker Threads inherit `process.env` (including `OPENAI_API_KEY`) by default**. Treat live chat as a local developer prototype, run it only in trusted environments, and use a scoped, low-limit API key.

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
│   vessel.ts (boundary guards, cap membrane, per-session FIFO queue)     │
│   worker-driver.ts / worker-entry.mjs (isolate pool + worker.terminate) │
│   log.ts (DurableVoyageLog + shadow-cloned State Cells)                 │
└───────────────────────────────┬─────────────────────────────────────────┘
                                │ Direct calls to verified pure functions
┌───────────────────────────────▼─────────────────────────────────────────┐
│ Layer 1: LemmaScript-Verified Kernel (`src/kernel/*.ts` -> Dafny)       │
│   keel.ts (57 VCs)      — swap/origin/effects/subtree-fence/RCU/session │
│   protocols.ts (60 VCs) — cap attenuation, unique keys, retraction, perm│
└───────────────────────────────┬─────────────────────────────────────────┘
                                │ `lemmascript-quint check` (zero duplication)
┌───────────────────────────────▼─────────────────────────────────────────┐
│ Layer 2: Multi-Actor Concurrency (`specs/keel.qnt` & `specs/effects.qnt`)│
│   321,252 + 38,707 distinct TLC states, 8 negative controls, 16 invs    │
│   runQuintMBT replays 116 live traces (incl. nested-Worker effects MBT) │
└─────────────────────────────────────────────────────────────────────────┘
```

#### Why the Kernel Splits Into Two Pure TypeScript Files

1. **[`src/kernel/protocols.ts`](src/kernel/protocols.ts)** holds the **unbounded open-protocol algebra** proved in Dafny (`proofs/src/kernel/protocols.dfy`, **60 VCs**):
   - Uses LemmaScript's Dafny-only `perm(a, b)` (multiset equality) to prove that `resolvePriorityChain` returns an exact descending-priority permutation of all matching contributions, plus companion Dafny laws:
     - `Lemma_RetractExactAfterAdd`: adding a contribution owned by `owner` and calling `retractOwnerContributions(..., owner)` yields the exact original sequence (zero hand-written undo closures).
     - `Lemma_PermPreservesProtocolCount`: protocol contribution counts are invariant under arbitrary reorderings (`Perm(a, b)`).
   - `generationWellFormed(mods, protos, contribs)` verifies unique module IDs, unique protocol IDs, unique `(protocolId, id)` contribution keys (`uniqueContributionIds`), existing protocol owners, capability authorization (`hasCapability`), exact `(target.moduleId, target.version)` matches, and `"unique"` cardinality `<= 1`.
   - `attenuateCaps` and `generationCapsSafe` prove monotone non-escalation (`granted ⊆ proposerCaps` and `rootCap ∉ granted`).

2. **[`src/kernel/keel.ts`](src/kernel/keel.ts)** holds the **generational swap, origin-authorized commit, invocation-tree effect authorization, rollback, split-phase RCU reclamation, and same-session exclusion guards** proved in Dafny (`proofs/src/kernel/keel.dfy`, **57 VCs** including 4 unbounded algebraic theorems) **AND** strictly lowered by `lemmascript-quint` into [`src/kernel/keel.contracts.qnt`](src/kernel/keel.contracts.qnt):
   - Avoids `null`/`undefined` (uses discriminated union `SwapPhase = Idle | Staged(candidateId, originInvokeId) | Shadow(candidateId, originInvokeId)`, closed `ancestors: Set<number>` on `InvocationRecord`, and `-1` sentinels), so `lemmascript-quint` emits every type, structural list fold (`countPinnedSteps`, `countSessionSteps`, `countRunningStep`, `countAuthorizedLiveInvocation`, `fenceInvocationSubtree`, `fenceStepInvocations`, `fenceGenerationInvocations`, `markStepAborting`), `*_ensures` predicate, and nondeterministic `*_valid` oracle with zero omitted functions.

#### Code Map & Three Execution Traces

Best reading order for navigating the codebase directly:

| Directory | Key files & symbols |
|---|---|
| `src/kernel/` | [`keel.ts`](src/kernel/keel.ts) (`GenRecord`, `SwapPhase`, `InvocationRecord`, `childEffectMode`, `fenceInvocationSubtree`, `canApplyLiveEffect`, `canStageGeneration`, `canCommitGeneration`, `nextRollbackAnchor`, `canStartStep`, `canBeginTerminateGeneration`) and [`protocols.ts`](src/kernel/protocols.ts) (`attenuateCaps`, `generationCapsSafe`, `hasModule`/`hasProtocol`/`hasModuleVersion`, `retractOwnerContributions`, `generationWellFormed`, `resolvePriorityChain`) |
| `src/runtime/` | [`log.ts`](src/runtime/log.ts) (`DurableVoyageLog`, `cloneCellsForShadow`), [`worker-entry.mjs`](src/runtime/worker-entry.mjs) (`makeCapProxy`, boot export check, `CAP_CANCELLED_TAG`), [`worker-driver.ts`](src/runtime/worker-driver.ts) (`WorkerThreadRuntime`, `spawnGeneration`, `cancelInvocationTree`, `settleInvocation`), and [`vessel.ts`](src/runtime/vessel.ts) (`Vessel`, `launchPinnedStep`, `proposeAndEvolve`, `handleCapCall`) |
| `src/plugins/` | [`blueprints.ts`](src/plugins/blueprints.ts) (`createBootstrapBlueprint`), [`core-agent.ts`](src/plugins/core-agent.ts) (`runTurn`, `normalizeToolOutput`), [`self-mod.ts`](src/plugins/self-mod.ts) (`applyBlueprintPatch`, `proposeEvolution`), [`mock-llm.ts`](src/plugins/mock-llm.ts), [`api-llm.ts`](src/plugins/api-llm.ts), [`basic-tools.ts`](src/plugins/basic-tools.ts) |
| `specs/` & `proofs/` | [`proofs/src/kernel/keel.dfy`](proofs/src/kernel/keel.dfy), [`proofs/src/kernel/protocols.dfy`](proofs/src/kernel/protocols.dfy), [`src/kernel/keel.contracts.qnt`](src/kernel/keel.contracts.qnt), [`specs/keel.qnt`](specs/keel.qnt), [`specs/effects.qnt`](specs/effects.qnt), and the 8 `specs/*_bug_*.qnt` negative controls |
| `tests/` & `demo/` | [`tests/keel_mbt.spec.ts`](tests/keel_mbt.spec.ts), [`tests/vessel_e2e.spec.ts`](tests/vessel_e2e.spec.ts), [`tests/theseus-c87fd6d.test.mjs`](tests/theseus-c87fd6d.test.mjs), [`demo/run-demo.ts`](demo/run-demo.ts), [`demo/chat.ts`](demo/chat.ts) |

1. **Trace 1 — Ordinary turn:** `Vessel.launchPinnedStep` queues FIFO per session (`drainSessionQueue`), pins the active generation via `startStep` (`canStartStep`), and dispatches `core-agent.runTurn` over `WorkerThreadRuntime.invoke` into `worker-entry.mjs`. Inside the Worker, `runTurn` calls `cap.call("cell.get")`, resolves `proto:turn-hook`, loops over `proto:llm` and `proto:tool` via `cap.call("protocol.invoke")` (which registers child `InvocationRecord`s), and persists the updated transcript via `cap.call("cell.set")`. Every host call crosses `Vessel.handleCapCall`, which checks fencing, `canAuthorize`, and `canApplyLiveEffect` before touching `DurableVoyageLog`.
2. **Trace 2 — Live self-evolution:** During a live turn, `self-mod.proposeEvolution` reads the current blueprint (`blueprint.get`), applies `applyBlueprintPatch`, and calls `cap.call("evolve.propose")`. `Vessel.handleCapCall` pins the authenticated `baseGenId`, `originInvokeId`, and `abortSignal` into `proposeAndEvolve`, which validates `generationCapsSafe` and `generationWellFormed`, stages and boots a shadow Worker (`spawnGeneration` verifies all contribution exports), runs host `shadowRunner` plus optional `shadowTest`/`shadowCheck` on fresh `cloneCellsForShadow()` copies, re-checks `canCommitGeneration` at commit time, flips `activeGenId` + marks the Worker live, and reclaims drained non-anchor generations via split-phase `beginTerminateGeneration` → `worker.terminate()` → `completeTerminateGeneration`.
3. **Trace 3 — Abort or `Promise.race` fencing:** On `abortStep`, timeout, or early `Promise.race` return (`settleInvocation`), `WorkerThreadRuntime.cancelInvocationTree` synchronously fences the entire invocation subtree via verified `fenceInvocationSubtree`, aborts every descendant's host `AbortSignal` (unwinding any in-flight `evolve.propose` or `shadowRunner`), posts `{ type: "abort" }` to the Worker, and starts the 300ms forced-settlement grace timer. Any late `cap.call("cell.set")` or late commit from a retained handle or detached child is rejected deterministically by `canApplyLiveEffect` and `canCommitGeneration`.

---

### 2. Case Studies: Real Concurrency Bugs Caught & Closed in the Formal Model

#### Bug 1 — Multi-hop rollback bricking (caught by Quint in 34ms)
Originally, reclamation only protected `activeGenId` and `activeGen.parentId`. Within 34ms (trace #4), Quint produced a 22-state counterexample (`G0 → G1 → G2 → terminate(G0) → rollback(G2 → G1)`) that left `G1`'s parent already dead.
**Fix:** Make **Gen 0 (Bootstrap Keel)** permanently un-reclaimable (`g.genId !== 0`), track an explicit `rollbackGenId` anchor, and prove `nextRollbackAnchor` falls back to `0` whenever an intermediate parent is gone.

#### Bug 2 — Split-phase async reclamation vs. rollback (caught during runtime review, then closed in Dafny + Quint + MBT)
Even after Bug 1 was fixed, the initial Quint spec modeled worker termination as *atomic*, whereas `Vessel.terminateGeneration(1)` ran `await this.workers.terminateGeneration(1)` *before* setting `terminated = true`. Rolling back `G3 → G2` during that `await` saw `G1.terminated === false`, picked `G1` as `G2`'s rollback anchor, and then finished killing `G1`—bricking the next rollback.
**Fix:** Split reclamation into two verified phases (`reclaiming: boolean` on `GenRecord`):
1. **`canBeginTerminateGeneration`** (synchronous control-plane reservation *before* `await worker.terminate()`): enforces `!g.reclaiming && !g.terminated && g.genId !== 0 && g.genId !== activeGenId && g.genId !== rollbackGenId && (swap.tag === "idle" || swap.candidateId !== g.genId) && countPinnedSteps(steps, g.genId) === 0`, setting `reclaiming = true`.
2. **`canCompleteTerminateGeneration`** (async completion after `worker.terminate()`): transitions `reclaiming → terminated`.
3. **`canUseAsRollbackAnchor`** excludes `reclaiming` generations so any overlapping rollback immediately falls back to Gen 0.

Both `specs/keel.qnt` (exhaustively verified by TLC + negative control `keel_bug_async_reclaim.qnt`) and the real Worker-Thread MBT driver now interleave rollbacks and upgrades *between* `beginTerminateGeneration` and `completeTerminateGeneration`.

#### Bugs 3, 4 & 5 — Same-session races, stale proposals, and invocation-lifetime effect authorization
- **Same-session exclusion:** `canStartStep` enforces `countSessionSteps(steps, sessionId) === 0` (`SessionExclusionInv` in TLC + negative control `keel_bug_session_race.qnt`), and `Vessel.launchPinnedStep` queues overlapping turns FIFO per session so unrelated sessions still run concurrently across generations.
- **Stale proposals:** `canStageGeneration` enforces `baseGenId === activeGenId` (`SwapCandidateInv` in TLC + negative control `keel_bug_stale_proposal.qnt`), preventing a turn pinned to a rolled-back generation from resurrecting rolled-back plugins.
- **Invocation lifetime & effect authorization (unified kernel principle):** Reviews exposed a family of nested-async bugs (`Promise.race` leaving detached children able to overwrite session state or commit a raced `evolve.propose`, shadow children writing live state after candidate promotion, and an aborted turn's pending evolution still committing via the 7-step trace `startStep → stage → beginShadow → abortStep → finishStep → shadowPass → commit`). Rather than leaving these solely in runtime glue, Theseus lifts `InvocationRecord` (with closed `ancestors: Set<number>` and frozen `mode: "live" | "shadow"`) and `originInvokeId` on `SwapPhase` directly into `keel.ts`, enforcing one unifying verified principle:
  > *Every host effect must belong to a still-authorized computation, including at the instant an asynchronous effect commits.*
  Proved unbounded in Dafny (`Lemma_FenceSubtreeBlocksAllDescendants`, `Lemma_ShadowNeverProducesLiveEffect`, `Lemma_FencedOriginCannotCommit`, `Lemma_AbortedStepOriginCannotCommit`), exhaustively model-checked in `specs/keel.qnt` + `specs/effects.qnt` (+ 3 new negative controls `keel_bug_aborted_commit.qnt`, `effects_bug_race_orphan.qnt`, `effects_bug_shadow_leak.qnt`), and replayed against real nested Node Worker Threads in `tests/keel_mbt.spec.ts`.

---

### 3. How `lemmascript-quint` Bridges Proofs to the Live Runtime

1. **Contract Emission (`lemmascript-quint check src/kernel/keel.ts`):**
   Reads LemmaScript's Typed IR (`lsc info --typed --bodies`) and generates `src/kernel/keel.contracts.qnt` with `*_ensures` predicates and nondeterministic `*_valid` oracles.
2. **Exhaustive Model Checking (`npm run verify:tlc`):**
   - `specs/keel.qnt` checks all **9 safety invariants** (`ActiveGenSoundInv`, `UnbrickableRollbackInv`, `RcuPinningInv`, `SwapCandidateInv`, `CommittedSoundInv`, `SessionExclusionInv`, `ReclaimingExclusiveInv`, `OriginAuthorizedCommitInv`, `NoBadTransitionInv`) across **321,252 distinct reachable TLC states** (`1,523,985` generated, depth 28, 0 violations in 15s).
   - `specs/effects.qnt` checks all **7 invocation-tree & effect-authorization invariants** (`AncestorClosureInv`, `AncestorFenceClosedInv`, `ShadowMonotonicInv`, `NoAuthorizedShadowOnLiveGenInv`, `OriginAuthorizedCommitInv`, `NoUnauthorizedLiveEffectInv`, `NoBadTransitionInv`) across **38,707 distinct reachable TLC states** (`309,264` generated, depth 15, 0 violations in 1.5s).
   - **8 negative controls** (`keel_bug_no_rcu.qnt`, `keel_bug_escalation.qnt`, `keel_bug_async_reclaim.qnt`, `keel_bug_session_race.qnt`, `keel_bug_stale_proposal.qnt`, `keel_bug_aborted_commit.qnt`, `effects_bug_race_orphan.qnt`, `effects_bug_shadow_leak.qnt`) confirm both TLC and the simulator catch every dropped guard.
3. **Contract Adequacy / Mutation Testing (`npm run verify:mutate`):**
   `lemmascript-quint mutate` challenges 40 sub-conjuncts against `specs/keel.qnt` (killing **19/40**) and 31 sub-conjuncts against `specs/effects.qnt` (killing **5/31**) in 300-sample simulation — killing `originInvokeId` checks on both `canStageGeneration` and `canCommitGeneration`, `!parent.fenced` and `!inv.fenced`, `baseGenId === activeGenId`, `countSessionSteps === 0`, split-phase `g.reclaiming`, RCU pinning, `shadowPassed`, capability subset, and well-formedness — with 0 emit/typecheck/runtime errors.
4. **Live Model-Based Testing (`tests/keel_mbt.spec.ts`):**
   `runQuintMBT` replays adversarial Quint traces step-by-step against the **real `Vessel` class**, checking canonical state projections after every step:
   - **60 `keel.qnt` control-plane traces (1,486 steps):** 100% coverage of all 11 actions (including `originInvokeId` and split-phase reclamation).
   - **16 `keel.qnt` real Worker-Thread traces (360 steps):** holds real in-flight Worker invocations open across upgrades/aborts and interleaves live `workers.terminateGeneration(gid)` shutdowns with rollbacks.
   - **40 `effects.qnt` nested-Worker traces (760 steps):** spawns real nested `protocol.invoke` children and shadow probe children inside Node Worker Threads, triggers `Promise.race`-style early returns, promotes candidates while shadow closures linger, and fires **439 adversarial `cap.call("cell.set")` probes** from live, settled, orphaned, aborted, and promoted-shadow closures, asserting bit-for-bit agreement with `Vessel.log` and `specs/effects.qnt`.

---

### 4. How the Worker-Thread Runtime Shell Works

1. **Isolate Lifecycle (`src/runtime/worker-driver.ts` + `src/runtime/worker-entry.mjs`):**
   - Each generation boots a fresh `new Worker(worker-entry.mjs, { workerData: { genId, isShadow, modules } })` under `bootTimeoutMs` (separate from `shadowTimeoutMs`).
   - File-backed modules load via `import(pathToFileURL(filePath).href + "?gen=...&v=...")`; dynamically self-authored modules load in-memory via `data:text/javascript;base64,...` inside the Worker's V8 isolate.
   - Each `invoke` message carries the slot's live `isShadow` boolean (`msg.isShadow`), so promoting a shadow Worker flips `cap.isShadow` to `false` immediately on its next invocation.
   - Every invocation gets a dedicated `AbortController` wired to `WorkerAbortMsg` (`cap.signal`). `terminateGeneration(genId)` calls `await worker.terminate()`, hard-killing synchronous `while (true) {}` loops or leaked timers.
2. **Host Capability Membrane (`Vessel.handleCapCall` in `src/runtime/vessel.ts`):**
   - Plugins post `{ type: "cap_req", req: { callId, moduleId, op, args } }` over the Worker's `MessagePort`.
   - `Vessel` looks up `moduleId` in `genId`'s immutable blueprint, checks Dafny-verified `canAuthorize(callerCaps, requiredCap)`, enforces `isShadow` restrictions (redirecting `cell.get`/`cell.set` to `shadowCells.get(genId)` and blocking `note.write` and `evolve.propose`), binds `evolve.propose` to `baseGenId: genId`, and resolves `protocol.invoke` against the caller's pinned `genId`.

---

### 5. Explicit Trust Boundary

- **Formally proved (unbounded Dafny, 117 VCs, 0 `assume`):** Capability attenuation & non-escalation (`attenuateCaps`, `canProposeCaps`, `generationCapsSafe`), exact owner-keyed retraction (`retractOwnerContributions`, `Lemma_RetractExactAfterAdd`), permutation-preserving priority resolution (`resolvePriorityChain`, `Lemma_PermPreservesProtocolCount`), referential `generationWellFormed` (including `uniqueContributionIds` and verified membership predicates `hasModule`, `hasProtocol`, `hasModuleVersion`), all swap / stale-proposal / origin-authorized-commit / rollback / split-phase RCU / session-exclusion / invocation-tree subtree-fencing / monotone shadow-mode / live-effect-authorization guards in `keel.ts`, plus 4 unbounded algebraic lemmas (`Lemma_FenceSubtreeBlocksAllDescendants`, `Lemma_ShadowNeverProducesLiveEffect`, `Lemma_FencedOriginCannotCommit`, `Lemma_AbortedStepOriginCannotCommit`).
- **Exhaustively model-checked (TLC, 321,252 + 38,707 distinct states + 8 negative controls):** Bounded multi-actor concurrent safety across staging, shadow testing, origin-bound commits, aborts, multi-hop rollbacks, same-session exclusion, stale proposals, and split-phase async RCU reclamation (`specs/keel.qnt`: `MAX_GENS = 4`, `MAX_STEPS = 3`, 2 sessions, depth 28), PLUS nested invocation trees bounded to four invocations (`specs/effects.qnt`: `MAX_GENS = 2`, `MAX_INVS = 4`, 1 session, depth 15), `Promise.race` early settlement, shadow-to-live isolation across promotion, and adversarial live-effect probes. Arbitrary-depth subtree fencing is proved unbounded in Dafny (`Lemma_FenceSubtreeBlocksAllDescendants`).
- **Empirically tested runtime shell (live MBT & e2e — bridges verified specs to live Node Worker Threads):** Bit-for-bit conformance of `Vessel` + real Node Worker Threads to BOTH `specs/keel.qnt` (76 traces) and `specs/effects.qnt` (40 nested-Worker traces with 439 adversarial `cell.set` probes), boot-time contribution export verification (`worker-entry.mjs`), immediate cancellation fencing with 300ms cooperative cleanup before forced settlement of uncooperative hangs, hung host `shadowRunner` unwinding, host `shadowRunner` enforcement, stale-origin host API guards, native OpenAI multi-tool-call protocol + group-safe compaction, non-JSON output normalization, partial-success durability, and 32 e2e + regression tests (30 on real Node 24 Worker Threads + 2 direct control-plane tests with `useWorkers: false`). Note that cancellation fences the invocation tree immediately via kernel-verified guards (revoking host-effect access before any cleanup runs), while the 300ms grace period governs forced settlement of uncooperative hangs; an uncooperative JS computation may still exist in the Worker isolate until generation reclamation calls `worker.terminate()` (e.g., via `/rollback` in `demo/chat.ts`).
- **Trusted Computing Base (not formally verified):**
  - **Node.js Worker-Thread / V8 sandbox boundary:** Worker Threads separate heaps and allow hard `worker.terminate()`, *not* adversarial OS-level confinement against malicious code importing `node:fs` or `node:child_process`, and **they inherit `process.env` (including `OPENAI_API_KEY`) by default**. Hardening untrusted third-party or adversarial code requires Node's `--permission` model, `module.registerHooks` import filtering, explicit `env` scrubbing + host-side LLM proxying, OS subprocesses, or Wasm components—without changing the verified kernel.
  - **External I/O & LLM APIs:** Disk durability of JSONL appends (`DurableVoyageLog`) and external network responses (`src/plugins/api-llm.ts`).

---

### 6. Command Reference

| Command | What it runs |
|---|---|
| `npm run typecheck` | Strict `tsc --noEmit` across kernel, runtime, plugins, tests, demo |
| `npm run verify:dafny` | `lsc gen-check` (additions-only) + axiom check + `dafny verify` on `keel.dfy` (57 VCs) & `protocols.dfy` (60 VCs) |
| `npm run verify:quint` | `lemmascript-quint check` + `quint typecheck` + Quint TS simulation (`keel.qnt` & `effects.qnt`) + 8 negative controls |
| `npm run verify:tlc` | Exhaustive TLC model checking (321,252 + 38,707 distinct states + 8 negative controls) |
| `npm run verify:mutate` | `lemmascript-quint mutate` contract adequacy check on `keel.ts` vs `keel.qnt` (40 clauses) & `effects.qnt` (31 clauses) |
| `npm run test:mbt` | Live `runQuintMBT` against `Vessel` (60 control-plane + 16 held-Worker + 40 nested-Worker `effects.qnt` traces = 116 traces) |
| `npm run test:e2e` | 32 end-to-end & regression tests (`vessel_e2e.spec.ts` + `theseus-c87fd6d.test.mjs`; 30 on real Node 24 Worker Threads + 2 direct control-plane tests) |
| `npm run demo` | Runnable walkthrough of agent-driven self-evolution, safety, fault isolation, RCU & multi-hop rollback |
| `npm run chat` | Interactive live LLM REPL (`node --env-file=.env demo/chat.ts`, see `.env.example`) |
| `npm run verify` | Runs `typecheck`, `dafny`, `quint`, `mbt`, `e2e`, and `demo` in one shot |
