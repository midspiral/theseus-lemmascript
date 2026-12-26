# Retrospective: Building and Verifying `theseus-lemmascript`

`theseus-lemmascript` started as an architectural experiment: can an agent harness stay **open-ended** (letting user space—or the agent itself—invent brand-new extension points at runtime), **state-preserving** (never dropping live transcripts or in-flight work across upgrades), and **unbrickably recoverable**, while proving the control-plane kernel in **LemmaScript (Dafny)** and **`lemmascript-quint` (Quint / TLC / `mutate` / live `runQuintMBT`)**?

Over six iterations of formal modeling and adversarial code review against real Node 24 Worker Threads, the project taught a sharper lesson than we expected:

> **Proving that code satisfies its contracts is only half the problem. The harder half is making sure the contracts actually capture the guarantees users care about.**

This retrospective records the exact counterexamples, runtime bugs, spec omissions, and verification surprises that shaped the prototype from initial commit (`d87f037`) to release.

---

## 1. The Evolution of the Verification Boundary

### Counterexample 1 — Multi-Hop Rollback Bricking (`d87f037`, caught by Quint in 34ms)

Our first design tried to protect rollback by refusing to terminate `activeGenId` and `activeGen.parentId`. Within 34ms (simulation trace #4), Quint produced a 22-state counterexample:

```text
G0 -> G1 -> G2 -> terminate(G0) -> rollback(G2 -> G1)
```

Once active moved to `G2`, `G0` was neither `active` nor `G2.parentId`, so reclamation killed `G0`. Rolling back to `G1` then left `G1` pointing at a dead `G0`, bricking further recovery.

**Fix:** Make Generation 0 (the **Bootstrap Keel**) permanently un-reclaimable (`g.genId !== 0`), track an explicit `rollbackGenId` anchor, and prove `nextRollbackAnchor` falls back to `0` whenever an intermediate parent is gone.

---

### Counterexample 2 — The Atomicity Gap: Split-Phase Reclamation & Session Races (`9a7b75c`, Review #1)

External review against real Node 24 Worker Threads uncovered five reproducible P1/P2 runtime bugs—the most revealing of which exposed a classic **model-vs-implementation atomicity gap**:

- **The model** treated `terminateGeneration(1)` as atomic.
- **The runtime** ran `await this.workers.terminateGeneration(1)` *before* recording `terminated = true`.
- **The live MBT suite** also awaited termination before taking the next step.

So the verified model excluded the exact interleaving that broke the runtime:

```text
G0 -> G1 -> G2 -> G3 -> beginTerminate(G1) [awaiting worker shutdown]
  -> rollback(G3 -> G2)  // saw G1.terminated === false, picked G1 as G2's anchor!
  -> completeTerminate(G1) // G2 now points at a dead anchor -> bricked!
```

A second P1 showed two overlapping turns in Session 1 across `G0` and `G1` both returning successfully while the slower `G0` turn silently overwrote the newer `G1` transcript.

**Fix:** Split reclamation into two verified phases (`reclaiming: boolean` on `GenRecord`) with `canBeginTerminateGeneration` (synchronous reservation before `await`), `canCompleteTerminateGeneration` (async completion), and `canUseAsRollbackAnchor` (excluding `reclaiming` generations); add `canStartStep` / `SessionExclusionInv` with per-session FIFO queueing in `Vessel.launchPinnedStep`; update the live Worker MBT driver to kick off `workers.terminateGeneration(gid)` *without* awaiting so rollbacks interleave against real Worker shutdowns; and add negative controls [`keel_bug_async_reclaim.qnt`](specs/keel_bug_async_reclaim.qnt) and [`keel_bug_session_race.qnt`](specs/keel_bug_session_race.qnt).

---

### Counterexample 3 — Stale Proposals After Rollback & Shadow-Gate Bypass (`90f9990`, Review #2)

Review #2 reproduced two more deterministic P1s:

1. **Stale proposal resurrection:** Install tagger as `G1`, start an evolution turn pinned to `G1`, immediately roll back to `G0`, and let the pinned turn finish. `blueprint.get` returned `G1`'s blueprint while `evolve.propose` accepted it on top of active `G0`, silently resurrecting the rolled-back tagger as `G2`.
2. **Host shadow gate bypass:** Agent-supplied `shadowCheck` accidentally bypassed the host's configured `shadowRunner`.

**Fix:** Enforce `baseGenId === activeGenId` inside verified `canStageGeneration` (`SwapCandidateInv` + negative control [`keel_bug_stale_proposal.qnt`](specs/keel_bug_stale_proposal.qnt)), bind `evolve.propose` to the proposing Worker's authenticated `genId`, and always run host `shadowRunner` + `shadowTest` + `shadowCheck` each against a fresh isolated clone of live session cells.

---

### Counterexample 4 — Nested Async Cancellation, `Promise.race`, and Shadow Leaks (`acd7f88` → `83d8164`, Reviews #3–#5)

Adding live OpenAI tool calling and an interactive REPL (`demo/chat.ts`) surfaced a whole cluster of nested asynchronous lifecycle bugs:

- A hung tool blocked the REPL from reading `/rollback` or `/quit`, making verified recovery unreachable from the interface.
- A throwing tool during shadow verification was swallowed into ordinary tool feedback instead of failing shadow verification.
- `Promise.race` settling a parent invocation detached its children without fencing them—letting an orphaned child overwrite newer session state after explicit cancellation or timeout, letting a **child spawned during shadow verification write into live state after candidate promotion** (even while still reporting `cap.isShadow === true`), and letting a nested tool racing `evolve.propose` against its own deadline commit `G1` *after* the outer turn reported `aborted: true`.
- Unawaited fire-and-forget `cap.call(...)` promises crashed the entire Worker isolate on cancellation via `unhandledRejection` (exposing a V8 nuance: `await` short-circuits native Promises and bypasses own-property `.then` overrides, so we settled on symbol-tagged `CAP_CANCELLED_TAG` errors with a narrow `unhandledRejection` guard in `worker-entry.mjs`).

We patched each runtime bug and added targeted regression tests (`tests/vessel_e2e.spec.ts` Tests 9–24). Everything went green—and yet **something felt off**.

---

### The Turning Point — Drawing the Verification Boundary Too Narrowly (`a6f6560`)

Looking back at [`specs/keel.qnt`](specs/keel.qnt) after Review #5 revealed why those bugs kept slipping past the formal suite:

```text
startStep
stageGeneration
beginShadow
abortStep
finishStep
shadowPass
commitGeneration
```

**That 7-step trace—a cancelled turn's evolution proposal committing after abort—was completely legal under our verified Quint specification.** Every invariant still held, because `SwapPhase` recorded `candidateId` with no record of which invocation originated the proposal. Even exhaustive exploration of an infinite state space could never have caught a bug the specification did not forbid.

Meanwhile, our real-worker MBT suite only replayed a minimal `echo.ping` worker—exercising lifecycle state transitions without exercising nested `protocol.invoke` children, `Promise.race` early settlement, or shadow children surviving promotion.

Rather than leaving invocation lifetime as untested runtime glue, we unified the entire family of bugs under **one verified kernel principle**:

> **Every host effect must belong to a still-authorized computation, including at the instant an asynchronous effect commits.**

We lifted `InvocationRecord` (carrying its closed `ancestors: Set<number>` set and frozen `mode: "live" | "shadow"`) and `originInvokeId` on `SwapPhase` directly into [`src/kernel/keel.ts`](src/kernel/keel.ts):

- **Closed ancestor sets** (`{invokeId}` for roots; `parent.ancestors ∪ {invokeId}` for children) made `fenceInvocationSubtree(invs, rootId)` a single structural pass—exact for arbitrary tree depth, with zero fixed-point loops in either Dafny or Quint.
- **Unbounded Dafny proofs** ([`proofs/src/kernel/keel.dfy`](proofs/src/kernel/keel.dfy), **57 VCs**) proved four algebraic theorems: `Lemma_FenceSubtreeBlocksAllDescendants`, `Lemma_ShadowNeverProducesLiveEffect`, `Lemma_FencedOriginCannotCommit`, and `Lemma_AbortedStepOriginCannotCommit`.
- **Two complementary TLC specs over one shared contract file (`src/kernel/keel.contracts.qnt`):**
  - [`specs/keel.qnt`](specs/keel.qnt) (`MAX_GENS = 4`, `MAX_STEPS = 3`, 2 sessions) exhaustively checks multi-hop rollback, split-phase reclamation, same-session exclusion, and origin-authorized commits (**321,252 distinct states**, depth 28, 15s).
  - [`specs/effects.qnt`](specs/effects.qnt) (`MAX_GENS = 2`, `MAX_INVS = 4`, 1 session) exhaustively checks deep 3-level invocation trees, `Promise.race` early settlement, shadow children surviving promotion, nested `evolve.propose` racing, and adversarial `attemptLiveEffect` probes (**38,707 distinct states**, depth 15, 1.5s).
- **Real nested-Worker MBT** ([`tests/keel_mbt.spec.ts`](tests/keel_mbt.spec.ts)) now replays 40 traces of `specs/effects.qnt` against real Node 24 Worker Threads that spawn real nested `protocol.invoke` children, settle parents early like `Promise.race`, retain leaked `cap` references across settlement/abort/promotion, and fire **439 adversarial `cap.call("cell.set")` probes** verified bit-for-bit against `Vessel.log`.

---

### Bonus Surprise — Why Negative Controls Pay for Themselves

When we first wrote negative control #6 ([`specs/keel_bug_aborted_commit.qnt`](specs/keel_bug_aborted_commit.qnt)) to reproduce the 7-step aborted-commit trace, **it passed 300/300 simulations without violating `OriginAuthorizedCommitInv`!**

Debugging the trace revealed a subtle Quint operator-precedence rule: assignment (`=`) binds *tighter* than `and`/`or`. So:

```qnt
lastCommitOriginOk' = lastCommitOriginOk and originOk
```

silently parsed as `(lastCommitOriginOk' = lastCommitOriginOk) and originOk`—turning our ghost safety oracle into an accidental guard requiring `originOk == true`! Parenthesizing boolean assignment right-hand sides (`lastCommitOriginOk' = (lastCommitOriginOk and originOk)`) immediately made negative controls #6–#8 fail as expected and jumped our `lemmascript-quint mutate` kill count on `keel.qnt` from 13 to **19/40**.

Two final review passes caught two smaller harness/API details we also closed:
- **Stale-origin host API:** `Vessel.stageGeneration` and `Vessel.proposeAndEvolve` now derive `baseGenId` from `originInvokeId`'s pinned generation when omitted and reject mismatched `(originInvokeId, baseGenId)` pairs.
- **Negative-control runner:** `runExpectFail` in [`scripts/verify.mjs`](scripts/verify.mjs) now checks that the failed run actually emitted an invariant-violation counterexample banner (both `error: Invariant violated` for simulator runs and `Error: Invariant ... is violated.` + `[violation] Found an issue` for TLC) rather than accepting any non-zero exit (such as a missing binary or syntax error).

---

## 2. Verification Growth Across Iterations

| Metric | Initial Prototype (`d87f037`) | Release Prototype |
|---|---|---|
| **Dafny VCs** (0 `assume`, `gen-check` ✓) | 71 (20 `keel` + 51 `protocols`) | **108** (57 `keel` incl. 4 lemmas + 51 `protocols`) |
| **Exhaustive TLC specs & states** | 1 spec (`keel.qnt`) | **2 specs** (`keel.qnt`: 321,252 states; `effects.qnt`: 38,707 states) |
| **Verified safety invariants** | 6 | **16** (9 in `keel.qnt` + 7 in `effects.qnt`) |
| **Negative controls** (caught by TLC & sim) | 2 | **8** (all verified to fail on invariant violation) |
| **Contract mutation kills** (`mutate`) | 10/34 | **19/40** (`keel.qnt`) + **5/31** (`effects.qnt`), 0 errors |
| **Live `runQuintMBT` traces** | 50 (`echo.ping` workers) | **116** (60 control-plane + 16 held-Worker + 40 nested-Worker `effects.qnt`) |
| **End-to-end & regression tests** | 4 | **32** (30 on real Node 24 Worker Threads + 2 direct control-plane tests with `useWorkers: false`) |

---

## 3. Three Categories of Bugs & Lessons for LemmaScript / `lemmascript-quint`

Looking across every issue we found, they split cleanly into three categories:

1. **Ordinary application bugs** — OpenAI multi-tool wire formatting, `BigInt`/circular tool-output normalization, REPL rendering, idle `SIGINT` exit. These belong outside formal verification and are best covered by deterministic regression tests.
2. **Implementation correspondence bugs** — Host APIs forgetting to derive `baseGenId` from `originInvokeId`, `runExpectFail` treating any crash as a caught negative control, or a `catch` block swallowing shadow errors. Model-based testing and strict test harnesses are the right defense.
3. **Specification omissions** — Atomic vs. split-phase worker termination, same-session exclusion across generations, invocation ownership across async commits, `Promise.race` subtree fencing, and frozen shadow mode across promotion. **These are the dangerous ones**, because a passing proof gives false confidence until the specification itself models the concurrency boundary.

Practical engineering takeaways for future LemmaScript + `lemmascript-quint` projects:

- **Examine every `await` for assumptions that concurrent execution could invalidate.** Not every async yield needs to be split in the formal model, but whenever a host transition spans an `await` whose intermediate state can be observed or raced by concurrent actions (like `worker.terminate()` overlapping a rollback, or `shadowRunner` overlapping an abort), split the Quint action into `begin*` and `complete*` so TLC explores interleavings across the yield point.
- **Decompose TLC specs over one shared `*.contracts.qnt`.** Putting multi-hop rollback (`MAX_GENS = 4`) and deep invocation trees (`MAX_INVS = 4`) in one monolithic model would explode the state space; splitting them into `specs/keel.qnt` (15s) and `specs/effects.qnt` (1.5s) importing the exact same lowered contracts kept exhaustive TLC fast without duplicating a single line of kernel code.
- **Always pair new invariants with negative controls and `mutate`.** Our Quint precedence mistake (`x' = a and b`) proved that an unchecked ghost invariant can silently become vacuous. Every invariant should have a failing negative control *and* a runner that verifies the failure was specifically an invariant violation.
- **Test real concurrency in MBT, not trivial mocks.** Replacing `echo.ping` with held in-flight Workers and nested `protocol.invoke` / `Promise.race` / leaked-`cap` Workers turned MBT from a smoke test into a genuine conformance bridge.

---

## 4. What Remains Outside the Proof

Keeping the trust boundary explicit is as important as the proofs themselves:

- **Node.js Worker Threads are heap-isolated, not OS sandboxes.** Worker Threads prevent shared-closure leaks and allow hard `worker.terminate()` on infinite loops, but they execute JavaScript locally and **inherit `process.env` (including `OPENAI_API_KEY`) by default**. Production isolation of untrusted or adversarially generated code requires Node `--permission` / module import hooks, OS subprocess sandboxing, or WebAssembly components—orthogonal to the verified kernel.
- **Immediate fencing, forced settlement, and CPU reclamation.** Cancellation fences the invocation tree immediately via kernel-verified guards, revoking all host-effect permissions before any cleanup runs. The 300ms grace period governs only how long the host waits for cooperative cleanup before force-settling an uncooperative invocation; the underlying JS computation may still persist inside the Worker isolate until generation reclamation runs `worker.terminate()` (e.g. via `/rollback`).
- **External I/O and LLM APIs.** Filesystem durability of JSONL appends (`DurableVoyageLog`) and external model responses (`src/plugins/api-llm.ts`) sit outside the formal model.
