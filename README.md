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
| **Unbounded Kernel Proofs** | [`src/kernel/keel.ts`](src/kernel/keel.ts) → [`proofs/src/kernel/keel.dfy`](proofs/src/kernel/keel.dfy) | Capability admission (`canProposeCaps`), swap phase guards, unbrickable `nextRollbackAnchor`, RCU `canTerminateGeneration`, pinned step counting & cooperative abort | **30 Dafny VCs ✓** (0 `assume`, `gen-check` ✓) |
| **Unbounded Open-Protocol Algebra** | [`src/kernel/protocols.ts`](src/kernel/protocols.ts) → [`proofs/src/kernel/protocols.dfy`](proofs/src/kernel/protocols.dfy) | Monotone `attenuateCaps` & `generationCapsSafe`, exact owner retraction (`Lemma_RetractExactAfterAdd`), full referential `generationWellFormed`, sorted `resolvePriorityChain` with `perm(...)`, order-independent `Lemma_PermPreservesProtocolCount` | **49 Dafny VCs ✓** (0 `assume`, `gen-check` ✓) |
| **Exhaustive Multi-Actor Protocol** | [`src/kernel/keel.contracts.qnt`](src/kernel/keel.contracts.qnt) + [`specs/keel.qnt`](specs/keel.qnt) | Concurrent sessions + staging/shadow/commit/abort/multi-hop rollback/RCU reclamation; `ActiveGenSoundInv`, `UnbrickableRollbackInv`, `RcuPinningInv`, `SwapCandidateInv`, `CommittedSoundInv` | **575,296 distinct TLC states** (3,174,025 generated, depth 25, **0 violations** in 4s) |
| **Negative Controls** | [`specs/keel_bug_no_rcu.qnt`](specs/keel_bug_no_rcu.qnt), [`specs/keel_bug_escalation.qnt`](specs/keel_bug_escalation.qnt) | Dropping RCU pin guard or monotone capability guard | **2/2 caught by TLC & simulator ✓** |
| **Contract Mutation Adequacy** | `lemmascript-quint mutate` on `src/kernel/keel.ts` | Sub-conjunct challenge of all `//@ ensures` clauses — kills every RCU / Bootstrap Keel / rollback-anchor / shadow-candidate / capability-subset / well-formedness / shadow-passed conjunct | **11 core conjuncts killed ✓** |
| **Live Runtime MBT** | [`tests/keel_mbt.spec.ts`](tests/keel_mbt.spec.ts) | `runQuintMBT` replayed bit-for-bit against real `Vessel` (60 traces / 1,290 steps, 100% of all 10 actions) + **real Node Worker Threads** (12 traces / 228 steps) | **72 live traces ✓** |
| **End-to-End Harness Suite** | [`tests/vessel_e2e.spec.ts`](tests/vessel_e2e.spec.ts) | Open-ended protocol invention (`proto:compactor-strategy`), capability non-escalation, crashing + infinite-loop shadow isolation, live 2-version RCU drain + multi-hop rollback | **4/4 e2e tests ✓** |

> **Real design bug caught during verification:** During initial Quint checking of `specs/keel.qnt`, Quint found a 22-state counterexample in 34ms where `G0 → G1 → G2 → terminate(G0) → rollback(G2 → G1)` left `G1`'s parent `G0` already terminated—bricking multi-hop rollback. This directly motivated adding the permanent Bootstrap Keel guard (`g.genId !== 0`) and verified `nextRollbackAnchor()` fallback to Gen 0, which TLC subsequently proved safe across all 575,296 distinct states.

## Trust Boundary

- **Proved:** All kernel state-machine guards, capability non-escalation/attenuation math, open-protocol referential well-formedness, owner-keyed retraction, permutation-preserving priority resolution, and multi-actor concurrent swap/rollback/RCU invariants.
- **Tested (MBT & e2e):** Equivalence between `specs/keel.qnt` and `Vessel` (including real Worker Thread lifecycle), shadow isolation, and end-to-end self-evolution scenarios.
- **Trusted TCB (not formally verified):** Node.js V8/Worker-Thread isolation semantics (hardening untrusted code further requires Node `--permission` / module-loader hooks or Wasm/subprocess isolation), OS filesystem/network I/O, and external LLM API behavior (`src/plugins/api-llm.ts`).

## Running Everything

Requires Node ≥ 24, Dafny 4.11+, Quint 0.32+, and built sibling checkouts of `../LemmaScript` and `../lemmascript-quint`:

```sh
npm run verify          # typecheck + Dafny (79 VCs + gen-check) + Quint sim + live MBT + e2e + demo
npm run verify:tlc      # exhaustive TLC model checking (575k states + 2 negative controls)
npm run verify:mutate   # lemmascript-quint clause & sub-conjunct mutation testing
npm run demo            # run the interactive Ship-of-Theseus self-evolution walkthrough
```
