# Theseus Essence

> **Theseus is a minimal verified microkernel for *reasonable reflection*: a live system can replace its own code across generations while an immutable kernel preserves continuity, authority, and rollback, and host-owned admission gates enforce *when* evidence must be checked (`preBootGate` before boot, `shadowGate` before commit), leaving the application to decide *what* constitutes evidence.**

The architecture can be understood completely without mentioning LLMs:
- **Protocols** describe *what* can change (`unique` or priority-`ordered`).
- **Generations** give changes an immutable identity.
- **Admission gates** determine *when* evidence is required (`preBootGate`, `shadowGate`).
- **Capabilities** constrain authority monotonically.
- **Pinning and rollback** preserve continuity and recovery.

---

## 1. The Whole Codebase at a Glance

| Layer | File | Lines | Purpose |
|---|---|---:|---|
| **Verified Kernel** | [`src/kernel.ts`](./src/kernel.ts) | 465 | Single LemmaScript file defining all 5 verified laws (open protocols, monotone caps, two-gate swap lifecycle, RCU pinning/rollback, effect authorization). |
| | [`src/kernel.contracts.qnt`](./src/kernel.contracts.qnt) | 299 | Auto-generated Quint contracts lowered from `src/kernel.ts` by `lemmascript-quint`. |
| **Runtime** | [`src/types.ts`](./src/types.ts) | 94 | Blueprint, `ModuleBundle` (`lang: "js" \| "ts"`, opaque host-only `meta`), `CapProxy`, and `VesselOptions` (`preBootGate`, `shadowGate`). |
| | [`src/worker.mjs`](./src/worker.mjs) | 153 | Node 24 Worker Thread entrypoint: loads inline JS, inline erasable TS (`stripTypeScriptTypes`), or `filePath`, verifies exports, bridges `cap.call`. |
| | [`src/vessel.ts`](./src/vessel.ts) | 857 | Protected host control plane, durable session state cells, Worker isolation, capability membrane, TOCTOU-free staging, and shutdown-safe async gates. |
| **Formal Proofs & Model** | [`proofs/src/kernel.dfy`](./proofs/src/kernel.dfy) | 571 | Unbounded Dafny verification of `src/kernel.ts` (**68 verified, 0 errors, 0 assumes**, checked via `lsc gen-check`). |
| | [`specs/kernel.qnt`](./specs/kernel.qnt) | 360 | Contract-linked transition-system model in Quint verifying all **7 global safety invariants** (exhaustively checked in TLC: **21,830,936 states / 2,985,057 distinct states**, depth 31). |
| | `specs/bug_*.qnt` (3 files) | 116 | Negative controls proving `OriginAuthorizedCommitInv`, `TwoGateAdmissionInv`, and `RcuPinningInv` catch real bugs in both Quint sim and TLC. |
| **Proof-Carrying Example** | [`examples/allocator/obligation.dfy`](./examples/allocator/obligation.dfy) | 56 | Immutable host proof obligations for `proto:allocator` (Boundedness, Budget Conservation, 2-Safety Resource Monotonicity). |
| | [`examples/allocator/proof-gate.ts`](./examples/allocator/proof-gate.ts) | 240 | Application-defined `preBootGate` (export binding + `lsc gen` + `lsc gen-check` + zero-axiom audit + `dafny verify --verify-included-files`) + `shadowGate` (empirical fairness). |
| | [`examples/allocator/candidates.ts`](./examples/allocator/candidates.ts) | 451 | Gen 0 greedy, 2×2 controls (all-zeros, revised hybrid `< 6`, axiom smuggler, broken unreferenced lemma), and verbatim LLM-authored `equal-share-v3` (both TS and Dafny proof verbatim from `pcc-allocator`). |
| | [`examples/allocator/demo.ts`](./examples/allocator/demo.ts) | 215 | Self-reflective demo: the Worker inspects its own durable `history` cell, observes starvation, and autonomously calls `cap.call("evolve", ...)` with inline `lang: "ts"` + `meta.proofDfy`. |
| **Verification** | [`tests/essence.test.ts`](./tests/essence.test.ts) | 373 | 7 core runtime & security tests (pre-boot blocking, TOCTOU, shutdown resurrection, failed bootstrap, non-cloneable payload, stale origin, non-escalation, shadow timeout/isolation, RCU + rollback + TS retraction). |
| | [`tests/kernel_mbt.test.ts`](./tests/kernel_mbt.test.ts) | 321 | Live Quint MBT conformance against real Node 24 Worker Threads (**40 traces, 980 steps** across all 14 actions, zero state repair). |
| | [`tests/allocator.test.ts`](./tests/allocator.test.ts) | 150 | End-to-end proof-carrying allocator 2×2 matrix, export-binding security check, and self-reflective evolution against real `lsc`, Dafny, and Workers. |
| | [`scripts/verify.mjs`](./scripts/verify.mjs) | 183 | Unified verification runner (`typecheck`, `dafny`, `quint`, `tlc`, `mutate`, `mbt`, `core`, `allocator`). |

**Core runtime (`src/` excluding generated contracts):** 1,569 lines (down from 4,855 lines across `src/` and `demo/` on `main`).
**Total repository code (including proofs, contracts, specs, MBT, example, tests, scripts):** 4,904 lines (down from ~11,500 lines on `main`).

---

## 2. How to Read & Vet Everything in 20 Minutes

1. **Minutes 1–5 — Read [`src/kernel.ts`](./src/kernel.ts).** Every safety guard in the entire system lives here as a pure TypeScript function.
2. **Minutes 6–10 — Read [`src/types.ts`](./src/types.ts), [`src/worker.mjs`](./src/worker.mjs), and [`src/vessel.ts`](./src/vessel.ts).** Focus on `boot()`, `evolve()`, `runStep()`, `rollback()`, `reclaimGeneration()`, and `handleCapCall()`.
3. **Minutes 11–15 — Inspect [`proofs/src/kernel.dfy`](./proofs/src/kernel.dfy) and [`specs/kernel.qnt`](./specs/kernel.qnt).** `lsc gen-check` binds `kernel.dfy` to `src/kernel.ts`; `lemmascript-quint check` binds `src/kernel.contracts.qnt` (imported by `specs/kernel.qnt`) to `src/kernel.ts`.
4. **Minutes 16–20 — Read [`examples/allocator/obligation.dfy`](./examples/allocator/obligation.dfy), [`examples/allocator/proof-gate.ts`](./examples/allocator/proof-gate.ts), and [`examples/allocator/demo.ts`](./examples/allocator/demo.ts).** Notice `src/` knows **nothing** about proofs, Dafny, or allocators — all proof semantics live purely in the application's `preBootGate`.

---

## 3. The Five Verified Kernel Laws & Seven Safety Invariants

| Law | Kernel Predicates (`src/kernel.ts`) | Dafny / Quint / TLC Guarantee |
|---|---|---|
| **1. Open Protocols & Soundness** | `generationValid`, `resolveProtocol`, `retractOwnerProtocols`, `retractOwnerContribs` | Unique IDs, valid references, `"unique"` cardinality `<= 1`, deterministic descending priority sort (`Theorem_ResolveProtocolSortedAndCount`), clean owner retraction. |
| **2. Monotone Authority** | `capsSafe`, `moduleCapsSafe` | Proposer must hold `cap:evolve`; no candidate module may request `cap:root` or any capability not held by the proposer. |
| **3. Two-Gate Origin-Bound Admission** | `canStage`, `canBeginShadow`, `canCommit`, `canAbortSwap` | Fresh `baseGenId === activeGenId`, authorized origin rechecked at commit (`OriginAuthorizedCommitInv`, verified by `bug_aborted_commit.qnt`), **`preBootPassed` required before shadow boot** (`Theorem_NoShadowWithoutPreBoot`, `TwoGateAdmissionInv`, verified by `bug_skip_preboot.qnt`). |
| **4. RCU Pinning & Unbrickable Rollback** | `canStartStep`, `canRollback`, `nextRollbackAnchor`, `canBeginReclaim`, `canFinishReclaim` | At most 1 step per session (`SessionExclusionInv`), in-flight steps stay pinned (`RcuPinningInv`, verified by `bug_no_rcu.qnt`), split-phase reclamation never reclaims Gen 0, active, rollback anchor, swap candidate, or pinned gens (`Theorem_NoReclaimWhilePinnedOrProtected`, `ActiveLiveInv`, `UnbrickableRollbackInv`). |
| **5. Effect Authorization & Shadow Taint** | `canApplyLiveEffect`, `childIsShadow` | Live durable cell writes require an active, unfenced, non-shadow invocation on a sound live committed generation; shadow taint is sticky across child invocations (`NoUnauthorizedEffectInv`). |

---

## 4. Two-Gate Evolution Lifecycle

```mermaid
flowchart LR
  P["Propose Blueprint<br/>(host or Worker cap.call('evolve'))"] --> S["Immutable Snapshot<br/>capsSafe + generationValid + canStage"]
  S --> G1["Gate 1: preBootGate<br/>(static evidence BEFORE Worker boot)"]
  G1 -- reject --> A1["abortSwap + cleanup<br/>(zero Worker spawned)"]
  G1 -- pass --> B["canBeginShadow<br/>spawnWorker(stagedBp, shadow=true)<br/>inline JS or lang:'ts'"]
  B --> G2["Gate 2: shadowGate<br/>(empirical evidence on cloned cells)"]
  G2 -- reject / timeout --> A2["fence + terminateWorker<br/>(live cells untouched)"]
  G2 -- pass --> C["canCommit (recheck origin)<br/>atomic flip activeGenId<br/>reclaimEligible()"]
```

Runtime invariants enforced directly in [`src/vessel.ts`](./src/vessel.ts) and covered by [`tests/essence.test.ts`](./tests/essence.test.ts):
- **Zero TOCTOU:** `evolve()` clones `params.blueprint` once into `stagedBp` before any checks; `preBootGate` inspects a clone of `stagedBp` and `spawnWorker` boots from `stagedBp`.
- **Zero post-shutdown resurrection:** `shutdown()` aborts an internal `AbortController` combined with any caller `AbortSignal`, so a pending `preBootGate` (for Gen 0 or a candidate) or in-flight `spawnWorker` never leaves a live Worker behind.
- **Failed bootstrap isolation:** `gen0.committed` starts `false` and flips `true` only after both `preBootGate` and `spawnWorker(0)` succeed.
- **Clone-error containment:** non-cloneable `runStep` payloads settle cleanly instead of throwing synchronously and wedging a session.
- **Stale origin binding:** Worker-originated proposals reject mismatched or omitted `baseGenId` when the origin invocation belongs to a non-active generation.

---

## 5. Self-Reflective Proof-Carrying Allocator: 2×2 Matrix

In [`examples/allocator/demo.ts`](./examples/allocator/demo.ts), the host sends ordinary allocation workloads (`runAndReflect`) to Session 1. Inside the Worker, `agent` inspects its own durable `history` cell, detects starvation on Gen 0 (`[10, 10, 10], 12 -> [10, 2, 0]`), and autonomously proposes replacements via `cap.call("evolve", ...)` with inline `lang: "ts"` and `meta.proofDfy`:

| Candidate (self-proposed via `evolve`) | `preBootGate` (Formal Dafny) | `shadowGate` (Empirical Fairness) | Outcome |
|---|---|---|---|
| **All-zeros** (`[0,0,0]`) | **PASS** (all 3 obligations) | **FAIL** (starves everyone) | `rejected_shadow` — Gen 0 stays active |
| **Hybrid (`budget < 6`)** (`[5,0,0]` → `[2,2,2]`) | **FAIL** (`ProveMonotonic` refuted) | *(passes all 3 empirical probes!)* | `rejected_preboot` — **no Worker booted** |
| **Axiom smuggler / broken helper / export spoof** | **FAIL** (audit / `--verify-included-files` / `exportName`) | — | `rejected_preboot` — **no Worker booted** |
| **Verbatim LLM-authored `equal-share-v3`** | **PASS** (0 errors, 0 assumes) | **PASS** (`[4,4,4]`, `[2,4,4]`, `[2,2,2,2]`) | **Committed live**; Turn 2 runs fair with 0 evolutions; clean rollback to Gen 0 |

Provenance & observations from the live LLM experiment (preserved on branch `pcc-allocator`):
1. **Verbatim replay:** Both `sourceTs` and `proofDfy` of `WINNING_LLM_EQUAL_SHARE` are verbatim from `pcc-allocator:examples/proof-carrying-allocator/runs/trial-2026-12-26T22-15-48-382Z.md`, where the live LLM kept its TypeScript byte-for-byte identical across 3 attempts and evolved only its *proof*.
2. **Formal soundness ≠ complete utility:** `equal-share-v3` achieves the mathematically greatest possible minimum allocation, yet on `[1, 1, 10]` with budget `12` returns `[1, 1, 4]` (leaving 6 units unallocated vs. greedy `[1, 1, 10]`).

### Honest Trusted Computing Base (TCB)

Running the exact verified inline TypeScript inside Node 24 removes manual JS↔Dafny porting drift, **not** the full translation gap. The TCB still includes:
- Semantic correspondence between Node 24 JS/IEEE-754 numbers (`|n| <= 2^53 - 1`) and LemmaScript's unbounded Dafny `int`/`seq<int>` translation (`lsc gen` / `lsc gen-check`).
- Dafny, Z3, Quint, TLC, and the static TS/Dafny purity/axiom audit in `examples/allocator/proof-gate.ts`.
- Node 24 Worker Thread isolation and the host control plane in `src/vessel.ts`.

---

## 6. Verification Commands

```bash
npm run verify      # typecheck + Dafny (68 VCs) + Quint (+ 3 negative controls) + live MBT + core tests + allocator suite
npm run verify:tlc  # exhaustive TLC (21.8M states) + 3 TLC negative controls
npm run demo        # run the self-reflective proof-carrying allocator demo
```
