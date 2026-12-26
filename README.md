# `theseus-lemmascript`

[![Verify](https://github.com/midspiral/theseus-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/theseus-lemmascript/actions/workflows/verify.yml)

A **Ship-of-Theseus** self-modifying, hot-swappable, open-protocol agent harness whose control-plane kernel is verified in-place with [**LemmaScript**](https://github.com/midspiral/LemmaScript) (Dafny) and [**`lemmascript-quint`**](https://github.com/midspiral/lemmascript-quint) (Quint + TLC + `mutate` + live `runQuintMBT`).

See **[TUTORIAL.md](TUTORIAL.md)** for a complete user guide and under-the-hood walkthrough.

## Core Thesis

Existing dynamic-composition architectures each drop one corner of the self-evolving harness trilemma:

- **Emacs / Smalltalk** are open-ended and preserve live state, but lack clean retraction, isolation, and unbrickability.
- **VSCode / static plugin hosts** isolate extensions, but freeze extension points at the host's ABI.
- **Cordis** achieves open-ended composition and clean retraction via `ctx.effect()`, but runs in a shared mutable JS heap with unchecked inverse/commutativity witnesses, discards component-local state on reload, and cascades provider reloads across dependent subtrees.

**Theseus** combines five structural primitives so key guarantees hold **by construction**:

1. **Protected Control Plane + Immutable Generations (`src/kernel/keel.ts`):** Every self-modification stages a fresh immutable generation (`idle → staged → shadow → commit | abort`), keeping Generation 0 (the **Bootstrap Keel**) permanently alive so multi-hop rollback can never brick recovery.
2. **First-Class Open Protocols with Owner-Keyed Retraction (`src/kernel/protocols.ts`):** The verified kernel knows *zero* agent/LLM concepts. User-space plugins mint open protocols (`proto:llm`, `proto:tool`, `proto:turn-hook`, or brand-new protocols like `proto:compactor-strategy`) with explicit merge policies (`unique`, `keyed-map`, `priority-chain`, `handler-stack`). Unloading an owner drops its rows relationally—no hand-written undo closures.
3. **RCU 2-Version Step Pinning (No Cascading Reloads):** In-flight agent turns stay pinned to their starting generation while new turns immediately dispatch against the newly committed generation. An old generation's Worker isolate is reclaimed only once `countPinnedSteps(steps, genId) === 0` and it is neither active nor the rollback anchor.
4. **Durable State Separate from Code + Symbolic Dispatch (`src/runtime/log.ts`):** Live session transcripts and state cells live in an append-only host log outside plugin heaps; contributions store symbolic `{ moduleId, version, exportName }` targets (no raw closures in state).
5. **Isolated Worker Threads + Monotone Capability Membrane (`src/runtime/worker-driver.ts`, `src/runtime/vessel.ts`):** Each generation runs in its own Node Worker Thread isolate. Shadow replay runs against cloned state cells with external writes blocked and hard timeouts (`worker.terminate()` reclaims crashing or infinite-looping plugins).

## Verification Coverage

| Layer | Artifact | Verified Properties | Status |
|---|---|---|---|
| **Unbounded Kernel Proofs** | [`src/kernel/keel.ts`](src/kernel/keel.ts) → [`proofs/src/kernel/keel.dfy`](proofs/src/kernel/keel.dfy) | Capability admission (`canProposeCaps`), stale-proposal guard (`canStageGeneration` `baseGenId === activeGenId`), unbrickable `canUseAsRollbackAnchor` + `nextRollbackAnchor`, split-phase RCU (`canBeginTerminateGeneration` / `canCompleteTerminateGeneration`), same-session exclusion (`canStartStep`), pinned step counting & cooperative abort | **32 Dafny VCs ✓** (0 `assume`, `gen-check` ✓) |
| **Unbounded Open-Protocol Algebra** | [`src/kernel/protocols.ts`](src/kernel/protocols.ts) → [`proofs/src/kernel/protocols.dfy`](proofs/src/kernel/protocols.dfy) | Monotone `attenuateCaps` & `generationCapsSafe`, exact owner retraction (`Lemma_RetractExactAfterAdd`), full referential `generationWellFormed` (incl. `uniqueContributionIds`), sorted `resolvePriorityChain` with `perm(...)`, order-independent `Lemma_PermPreservesProtocolCount` | **51 Dafny VCs ✓** (0 `assume`, `gen-check` ✓) |
| **Exhaustive Multi-Actor Protocol** | [`src/kernel/keel.contracts.qnt`](src/kernel/keel.contracts.qnt) + [`specs/keel.qnt`](specs/keel.qnt) | Concurrent sessions + staging/baseGenId/shadow/commit/abort/multi-hop rollback/split-phase async RCU reclamation; `ActiveGenSoundInv`, `UnbrickableRollbackInv`, `RcuPinningInv`, `SwapCandidateInv`, `CommittedSoundInv`, `SessionExclusionInv`, `ReclaimingExclusiveInv` | **256,704 distinct TLC states** (1,167,129 generated, depth 28, **0 violations** in 2s) |
| **Negative Controls** | [`specs/keel_bug_no_rcu.qnt`](specs/keel_bug_no_rcu.qnt), [`specs/keel_bug_escalation.qnt`](specs/keel_bug_escalation.qnt), [`specs/keel_bug_async_reclaim.qnt`](specs/keel_bug_async_reclaim.qnt), [`specs/keel_bug_session_race.qnt`](specs/keel_bug_session_race.qnt), [`specs/keel_bug_stale_proposal.qnt`](specs/keel_bug_stale_proposal.qnt) | Dropping RCU pin guard, capability guard, async-reclaim rollback check, same-session exclusion, or stale-proposal `baseGenId` check | **5/5 caught by TLC & simulator ✓** |
| **Contract Mutation Adequacy** | `lemmascript-quint mutate` on `src/kernel/keel.ts` | Sub-conjunct challenge of all `//@ ensures` clauses — kills `baseGenId === activeGenId`, session exclusion, split-phase `g.reclaiming`, RCU pinning, capability subset, well-formedness, and `shadowPassed` | **13/38 core conjuncts killed ✓** (0 emit/typecheck errors) |
| **Live Runtime MBT** | [`tests/keel_mbt.spec.ts`](tests/keel_mbt.spec.ts) | `runQuintMBT` replayed bit-for-bit against real `Vessel` (60 traces / 1,494 steps, 100% of all 11 actions) + **real Node Worker Threads** (16 traces / 363 steps with overlapping async worker reclamation) | **76 live traces ✓** |
| **End-to-End & Regression Suite** | [`tests/vessel_e2e.spec.ts`](tests/vessel_e2e.spec.ts), [`tests/theseus-c87fd6d.test.mjs`](tests/theseus-c87fd6d.test.mjs) | Agent-driven observe→shadow-test→install→replace→retract self-evolution, native multi-tool-call OpenAI protocol + group-safe compaction, non-JSON tool output normalization, boot export checks, structured child & host-op cancellation + shadow-to-live isolation, nested abort + invocation-tree fencing + aborted-proposal/hung-`shadowRunner` unwinding, partial-success durability, live `demo/chat.ts` SIGINT exit, stale-proposal rejection, host `shadowRunner` enforcement, capability non-escalation, deterministic RCU drain + rollback, and all 6 reviewer regression checks | **30/30 tests ✓** |

> **Real design bug caught during verification:** During initial Quint checking of `specs/keel.qnt`, Quint found a 22-state counterexample in 34ms where `G0 → G1 → G2 → terminate(G0) → rollback(G2 → G1)` left `G1`'s parent `G0` already terminated—bricking multi-hop rollback. This directly motivated adding the permanent Bootstrap Keel guard (`g.genId !== 0`) and verified `nextRollbackAnchor()` fallback to Gen 0, which TLC subsequently proved safe across all 575,296 distinct states.

## Trust Boundary

- **Proved (Dafny, 83 VCs, 0 `assume`):** All kernel state-machine guards (`keel.ts`), capability non-escalation/attenuation math, open-protocol referential well-formedness (including unique `(protocolId, id)` keys), owner-keyed retraction, and permutation-preserving priority resolution (`protocols.ts`).
- **Exhaustively model-checked (TLC, 256,704 states, depth 28):** Multi-actor concurrent swap, stale-proposal rejection, same-session exclusion, multi-hop rollback, and split-phase async RCU reclamation invariants (`specs/keel.qnt` + 5 negative controls).
- **Tested runtime shell (MBT & e2e — not formally proved in Dafny/TLC):** Bit-for-bit conformance of `Vessel` + real Worker Threads to `specs/keel.qnt` (76 live traces), boot-time export verification (`worker-entry.mjs`), structured child cancellation & per-invocation frozen `isShadow` isolation (`worker-driver.ts`), unified invocation-tree cancellation & immediate `invokeId` fencing (`worker-driver.ts`, `vessel.ts`) — including blocking already-started `evolve.propose` / hung host `shadowRunner`s after cancellation and 300ms graceful-then-forced settlement for uncooperative hangs — native multi-tool-call protocol, group-safe compaction, non-JSON output normalization, and partial-success durability. Note that forced abort settlement immediately revokes access to host effects via fencing, while an uncooperative JS computation may still exist inside the Worker isolate until generation reclamation runs `worker.terminate()` (e.g., on `/rollback`).
- **Trusted TCB (not formally verified):** Node.js V8/Worker-Thread isolation semantics (hardening untrusted code further requires Node `--permission` / module-loader hooks or Wasm/subprocess isolation), OS filesystem/network I/O, and external LLM API behavior (`src/plugins/api-llm.ts`).

## Running Everything

Requires Node ≥ 24, Dafny 4.11+, Quint 0.32+, and built sibling checkouts of `../LemmaScript` and `../lemmascript-quint`:

```sh
npm run verify          # typecheck + Dafny (83 VCs + gen-check) + Quint sim + live MBT + e2e + demo
npm run verify:tlc      # exhaustive TLC model checking (256k states + 5 negative controls)
npm run verify:mutate   # lemmascript-quint clause & sub-conjunct mutation testing
npm run demo            # run the interactive Ship-of-Theseus self-evolution walkthrough
```
