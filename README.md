# `theseus-lemmascript`

[![Verify](https://github.com/midspiral/theseus-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/theseus-lemmascript/actions/workflows/verify.yml)

A **Ship-of-Theseus** self-modifying, hot-swappable, open-protocol agent harness whose control-plane kernel is verified in-place with [**LemmaScript**](https://github.com/midspiral/LemmaScript) (Dafny) and [**`lemmascript-quint`**](https://github.com/midspiral/lemmascript-quint) (Quint + TLC + `mutate` + live `runQuintMBT`). More broadly, it is a laboratory for **reasonable reflection**—exploring how a live system can modify its own behavior while preserving mechanically checked invariants, and what additional evidence should govern the admission and reversal of modifications.

## Try the Demo in 5 Seconds (Node 24 Only)

No `npm install`, no API key, and no Dafny/Quint installation required to run the live walkthrough or the full 32-test suite:

```sh
git clone https://github.com/midspiral/theseus-lemmascript.git
cd theseus-lemmascript
npm run demo        # live self-evolution walkthrough on real Node 24 Worker Threads
npm run test:e2e    # 32 end-to-end & concurrency regression tests
```

`npm run demo` runs a live session where an agent on **Gen 0** watches its transcript grow, invents a brand-new `proto:compactor-strategy` open protocol, shadow-tests it against cloned prior turns, commits **Gen 1**, swaps the strategy (**Gen 2**), cleanly retracts it (**Gen 3**), gets blocked trying to escalate capabilities, gets hard-terminated on an infinite-loop plugin (`while (true) {}`), holds a turn pinned across two live upgrades (RCU 2-version coexistence), and rolls back through multiple hops all the way to the permanent Bootstrap Keel (**Gen 0**).

See **[TUTORIAL.md](TUTORIAL.md)** for a complete user guide and architecture walkthrough, and **[RETROSPECTIVE.md](RETROSPECTIVE.md)** for the real counterexamples and concurrency lessons discovered while building it.

---

## Core Idea: Effect Authorization at Commit Time

Existing dynamic-composition architectures each drop one corner of the self-evolving harness trilemma:

- **Emacs / Smalltalk** are open-ended and preserve live state, but lack clean retraction, isolation, and unbrickability.
- **VSCode / static plugin hosts** isolate extensions, but freeze extension points at the host's ABI.
- **Cordis** achieves open-ended composition and clean retraction via `ctx.effect()`, but runs in a shared mutable JS heap with unchecked undo witnesses, discards component-local state on reload, and cascades provider reloads across dependent subtrees.

**Theseus** combines immutable Worker-Thread generations, user-space open protocols with relational owner-keyed retraction, RCU 2-version step pinning, durable host-side state cells, and **verified invocation-tree effect authorization** governed by one unifying principle:

> **Every host effect must belong to a still-authorized computation, including at the instant an asynchronous effect commits.**

Why *at commit time*? Consider a cancelled turn whose tool already started proposing a new generation:

```text
startStep -> stageGeneration -> beginShadow -> abortStep -> finishStep -> shadowPass -> commitGeneration
```

If the control plane checks authorization only when staging—or relies only on cooperative cancellation—shadow verification can finish *after* the originating turn aborted or settled early via `Promise.race`, committing an unauthorized generation anyway. The same principle unifies detached `Promise.race` children attempting late `cell.set` writes and shadow-probe children attempting to leak into live state after candidate promotion. In Theseus, `InvocationRecord` (with closed `ancestors` sets and frozen `live`/`shadow` mode) and `originInvokeId` on `SwapPhase` are first-class verified kernel concepts in [`src/kernel/keel.ts`](src/kernel/keel.ts).

---

## Verification Coverage

The verification stack separates **unbounded mathematical proofs**, **bounded exhaustive model checking**, and **empirical runtime conformance**:

### 1. Unbounded Proofs (Dafny — 117 VCs, 0 `assume`, `gen-check` ✓)

Holds for **arbitrary** numbers of generations, steps, invocations, tree depths, modules, protocols, and contributions:

- **[`src/kernel/keel.ts`](src/kernel/keel.ts) → [`proofs/src/kernel/keel.dfy`](proofs/src/kernel/keel.dfy) (57 VCs):** Capability non-escalation (`canProposeCaps`), stale-proposal & origin-authorization guards (`canStageGeneration`, `canCommitGeneration`), closed-ancestor subtree fencing (`fenceInvocationSubtree`, `fenceStepInvocations`, `fenceGenerationInvocations`), monotone shadow mode (`childEffectMode`), unified live-effect guard (`canApplyLiveEffect`), unbrickable rollback (`canUseAsRollbackAnchor`, `nextRollbackAnchor`), split-phase RCU reclamation (`canBeginTerminateGeneration`, `canCompleteTerminateGeneration`), same-session exclusion (`canStartStep`), plus 4 unbounded algebraic theorems (`Lemma_FenceSubtreeBlocksAllDescendants`, `Lemma_ShadowNeverProducesLiveEffect`, `Lemma_FencedOriginCannotCommit`, `Lemma_AbortedStepOriginCannotCommit`).
- **[`src/kernel/protocols.ts`](src/kernel/protocols.ts) → [`proofs/src/kernel/protocols.dfy`](proofs/src/kernel/protocols.dfy) (60 VCs):** Monotone `attenuateCaps` & `generationCapsSafe`, exact owner-keyed retraction (`Lemma_RetractExactAfterAdd`), full referential `generationWellFormed` (including unique `(protocolId, id)` keys and verified existential membership predicates `hasModule`, `hasProtocol`, `hasModuleVersion`), sorted `resolvePriorityChain` with `perm(...)`, and order-independent `Lemma_PermPreservesProtocolCount`.

### 2. Bounded Exhaustive Model Checking (Quint / TLC — 359,959 distinct states + 8 negative controls)

Imports the exact contracts lowered from `src/kernel/keel.ts` into [`src/kernel/keel.contracts.qnt`](src/kernel/keel.contracts.qnt) and exhaustively explores finite concurrency bounds:

- **[`specs/keel.qnt`](specs/keel.qnt) (`KeelSafety`, 9 invariants, `MAX_GENS = 4`, `MAX_STEPS = 3`, 2 sessions):** **321,252 distinct TLC states** (1,523,985 generated, depth 28, **0 violations** in 15s) covering concurrent staging, stale proposals, origin-authorized commits, multi-hop rollback, same-session exclusion, and split-phase async RCU reclamation.
- **[`specs/effects.qnt`](specs/effects.qnt) (`EffectsSafety`, 7 invariants, `MAX_GENS = 2`, `MAX_INVS = 4`, 1 session):** **38,707 distinct TLC states** (309,264 generated, depth 15, **0 violations** in 1.5s) covering nested invocation trees (up to 4 invocations), `Promise.race` early settlement, shadow children surviving candidate promotion, nested `evolve.propose` racing, step aborts, and adversarial `attemptLiveEffect` probes.
- **8/8 Negative Controls** (all verified by `scripts/verify.mjs` to fail specifically on their target invariant violation in both TLC and simulator): [`keel_bug_no_rcu.qnt`](specs/keel_bug_no_rcu.qnt), [`keel_bug_escalation.qnt`](specs/keel_bug_escalation.qnt), [`keel_bug_async_reclaim.qnt`](specs/keel_bug_async_reclaim.qnt), [`keel_bug_session_race.qnt`](specs/keel_bug_session_race.qnt), [`keel_bug_stale_proposal.qnt`](specs/keel_bug_stale_proposal.qnt), [`keel_bug_aborted_commit.qnt`](specs/keel_bug_aborted_commit.qnt), [`effects_bug_race_orphan.qnt`](specs/effects_bug_race_orphan.qnt), [`effects_bug_shadow_leak.qnt`](specs/effects_bug_shadow_leak.qnt).
- **Contract Mutation Adequacy (`npm run verify:mutate`):** `lemmascript-quint mutate` kills **19/40** sub-conjuncts against `keel.qnt` and **5/31** against `effects.qnt` (0 emit/typecheck/runtime errors), including both `originInvokeId` checks, `!parent.fenced`, `!inv.fenced`, `baseGenId === activeGenId`, session exclusion, split-phase `g.reclaiming`, RCU pinning, capability subset, well-formedness, and `shadowPassed`.

### 3. Empirical Runtime Conformance & End-to-End Tests

Tests that the live TypeScript runtime faithfully realizes the verified specs and handles real-world JS/Worker/LLM edge cases:

- **Live Model-Based Testing ([`tests/keel_mbt.spec.ts`](tests/keel_mbt.spec.ts) — 116 traces, 2,606 steps):**
  - 60 `keel.qnt` control-plane traces (1,486 steps, 100% of all 11 actions),
  - 16 `keel.qnt` held-Worker traces (360 steps, real in-flight Workers + overlapping async reclamation),
  - 40 `effects.qnt` **nested-Worker traces** (760 steps, 100% of all 12 actions) spawning real nested `protocol.invoke` children & shadow children, settling parents early like `Promise.race`, retaining leaked `cap` handles across settlement/promotion, and firing **439 adversarial `cap.call("cell.set")` probes** verified bit-for-bit against `Vessel.log`.
- **End-to-End & Regression Suite ([`tests/vessel_e2e.spec.ts`](tests/vessel_e2e.spec.ts), [`tests/theseus-c87fd6d.test.mjs`](tests/theseus-c87fd6d.test.mjs) — 32/32 tests ✓; 30 on real Node 24 Worker Threads + 2 direct control-plane tests with `useWorkers: false`):** Agent-driven observe→shadow-test→install→replace→retract evolution, native OpenAI multi-tool-call protocol + group-safe compaction, non-JSON tool output normalization, boot export validation, direct control-plane kernel rejection of the 7-step aborted-origin commit trace and stale-origin host API calls (Tests 25–26), structured child & host-op cancellation, shadow-to-live isolation, hung host `shadowRunner` unwinding, partial-success durability, idle `demo/chat.ts` `SIGINT` exit, and all 6 original reviewer regressions.

---

## Live Chat & Security Limitations

You can also try an interactive LLM-driven self-evolving REPL using any OpenAI-compatible endpoint:

```sh
cp .env.example .env   # set OPENAI_API_KEY and OPENAI_MODEL
npm run chat           # interactive REPL with /rollback, /status, /protocols, Ctrl+C abort
```

> **Important security boundary (research prototype):**
> - **Generated plugin JavaScript executes locally** inside Node.js Worker Threads.
> - **Node Worker Threads isolate V8 heaps and support hard `worker.terminate()`, not OS-level confinement:** they inherit `process.env` (including `OPENAI_API_KEY`) by default and do not block importing Node built-ins (`node:fs`, `node:child_process`) without additional sandboxing (`--permission`, module import hooks, OS containers, or Wasm).
> - Run `npm run chat` only in trusted local development environments with a scoped, low-limit API key.
> - Cancellation immediately fences the invocation tree via kernel-verified guards, revoking host-effect access before any cleanup runs. The 300ms grace period governs only cooperative cleanup before forced settlement of uncooperative hangs; an uncooperative JS loop may continue consuming CPU inside its Worker isolate until generation reclamation calls `worker.terminate()` (e.g., via `/rollback`).
> - External I/O durability (`DurableVoyageLog` JSONL appends) and external LLM responses (`src/plugins/api-llm.ts`) are part of the unverified TCB.

---

## Running Full Verification

Requires Node ≥ 24, Dafny 4.11+, Quint 0.32+, Java 21 (for TLC), and built sibling checkouts of `../LemmaScript` and `../lemmascript-quint`:

```sh
npm run verify          # typecheck + Dafny (117 VCs + gen-check) + Quint sim (8 neg controls) + live MBT (116 traces) + e2e (32 tests) + demo
npm run verify:tlc      # exhaustive TLC model checking (321k + 38k states + 8 negative controls)
npm run verify:mutate   # lemmascript-quint clause & sub-conjunct mutation testing (keel.qnt + effects.qnt)
npm run demo            # zero-dependency Ship-of-Theseus self-evolution walkthrough (Node 24 only)
```
