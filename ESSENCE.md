# Theseus Essence

> **Theseus is a minimal verified microkernel for *reasonable reflection*: a live system can replace its own code across generations while an immutable kernel preserves continuity, authority, and rollback, and host-owned admission gates enforce *when* evidence must be checked (`preBootGate` before boot, `shadowGate` before commit), leaving the application to decide *what* constitutes evidence.**

This branch (`essence`) distills Theseus down to **nothing superfluous and everything consequential** — small enough to read end-to-end in 20 minutes and vouch for every single line.

---

## 1. The Whole Codebase at a Glance

| Layer | File | Lines | Purpose |
|---|---|---:|---|
| **Verified Kernel** | [`src/kernel.ts`](./src/kernel.ts) | 461 | Single LemmaScript file defining all 5 verified laws (open protocols, monotone caps, two-gate swap lifecycle, RCU pinning/rollback, effect authorization). |
| **Runtime** | [`src/types.ts`](./src/types.ts) | 92 | Blueprint, `ModuleBundle` (`lang: "js" \| "ts"`, opaque host-only `meta`), `CapProxy`, and `VesselOptions` (`preBootGate`, `shadowGate`). |
| | [`src/worker.mjs`](./src/worker.mjs) | 153 | Node 24 Worker Thread entrypoint: loads inline JS, inline erasable TS (`stripTypeScriptTypes`), or `filePath`, verifies exports, bridges `cap.call`. |
| | [`src/vessel.ts`](./src/vessel.ts) | 812 | Protected host control plane, durable session state cells, Worker isolation, capability membrane, TOCTOU-free staging, and shutdown-safe async gates. |
| **Formal Proofs & Model** | [`proofs/src/kernel.dfy`](./proofs/src/kernel.dfy) | 567 | Unbounded Dafny verification of `src/kernel.ts` (**68 verified, 0 errors, 0 assumes**, checked via `lsc gen-check`). |
| | [`specs/kernel.qnt`](./specs/kernel.qnt) | 364 | Transition-system safety model in Quint verifying all 6 global invariants across interleavings. |
| **Proof-Carrying Example** | [`examples/allocator/obligation.dfy`](./examples/allocator/obligation.dfy) | 56 | Immutable host proof obligations for `proto:allocator` (Boundedness, Budget Conservation, 2-Safety Resource Monotonicity). |
| | [`examples/allocator/proof-gate.ts`](./examples/allocator/proof-gate.ts) | 234 | Application-defined `preBootGate` (`lsc gen`, `lsc gen-check`, zero-axiom audit, `dafny verify --verify-included-files`) + `shadowGate` (empirical fairness). |
| | [`examples/allocator/candidates.ts`](./examples/allocator/candidates.ts) | 438 | Gen 0 greedy, 2×2 controls (all-zeros, revised hybrid `< 6`, axiom smuggler, broken unreferenced lemma), and verbatim LLM-authored `equal-share-v3`. |
| | [`examples/allocator/demo.ts`](./examples/allocator/demo.ts) | 140 | Self-contained runnable demo exercising Worker-originated `cap.call("evolve", ...)` with inline `lang: "ts"` + `meta.proofDfy`, live continuity, and rollback. |
| **Verification** | [`tests/essence.test.ts`](./tests/essence.test.ts) | 310 | 6 core runtime & security tests (pre-boot blocking, TOCTOU defense, shutdown defense, non-escalation, shadow timeout/isolation, RCU + rollback + TS retraction). |
| | [`tests/allocator.test.ts`](./tests/allocator.test.ts) | 145 | End-to-end proof-carrying allocator 2×2 matrix against real `lsc`, real Dafny, and real Node 24 Workers. |
| | [`scripts/verify.mjs`](./scripts/verify.mjs) | 79 | Single verification runner (`typecheck`, `dafny`, `quint`, `core`, `allocator`). |

**Total `src/`:** 1,518 lines (down from 4,855 lines across `src/` and `demo/` on `main`).
**Total repository code (including proofs, specs, example, tests, scripts):** 3,851 lines (down from ~11,500 lines on `main`).

---

## 2. How to Read & Vet Everything in 20 Minutes

1. **Minutes 1–5 — Read [`src/kernel.ts`](./src/kernel.ts).** Every safety guard in the entire system lives here as a pure TypeScript function.
2. **Minutes 6–10 — Read [`src/types.ts`](./src/types.ts), [`src/worker.mjs`](./src/worker.mjs), and [`src/vessel.ts`](./src/vessel.ts).** Focus on `boot()`, `evolve()`, `runStep()`, `rollback()`, `reclaimEligible()`, and `handleCapCall()`.
3. **Minutes 11–15 — Inspect [`proofs/src/kernel.dfy`](./proofs/src/kernel.dfy) and [`specs/kernel.qnt`](./specs/kernel.qnt).** Notice `lsc gen-check` proves `kernel.dfy` is an additions-only extension of `src/kernel.ts`, with zero `assume`/`axiom` statements.
4. **Minutes 16–20 — Read [`examples/allocator/obligation.dfy`](./examples/allocator/obligation.dfy), [`examples/allocator/proof-gate.ts`](./examples/allocator/proof-gate.ts), and [`examples/allocator/demo.ts`](./examples/allocator/demo.ts).** Notice the kernel knows **nothing** about proofs, Dafny, or allocators — all proof semantics live purely in the application's `preBootGate`.

---

## 3. The Five Verified Kernel Laws

| Law | Kernel Predicate (`src/kernel.ts`) | Dafny / Quint Guarantee |
|---|---|---|
| **1. Open Protocols & Referential Soundness** | `generationValid`, `resolveProtocol`, `retractOwnerProtocols`, `retractOwnerContribs` | Unique IDs, valid module/protocol references, `"unique"` cardinality `<= 1`, deterministic descending priority sort (`Theorem_ResolveProtocolSortedAndCount`), clean owner retraction. |
| **2. Monotone Authority** | `capsSafe`, `moduleCapsSafe` | Proposer must hold `cap:evolve`; no candidate module may request `cap:root` or any capability not held by the proposer. |
| **3. Two-Gate Admission** | `canStage`, `canBeginShadow`, `canCommit`, `canAbortSwap` | Fresh `baseGenId === activeGenId`, authorized origin at both stage and commit, **`preBootPassed` required before shadow boot** (`Theorem_NoShadowWithoutPreBoot`), `shadowPassed` required before commit. |
| **4. RCU Pinning & Unbrickable Rollback** | `canStartStep`, `canRollback`, `nextRollbackAnchor`, `canBeginReclaim`, `canFinishReclaim` | At most 1 step per session (`SessionExclusionInv`), in-flight steps stay pinned (`RcuPinningInv`), split-phase reclamation never reclaims Gen 0, active, rollback anchor, swap candidate, or pinned gens (`Theorem_NoReclaimWhilePinnedOrProtected`, `UnbrickableRollbackInv`). |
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

Two subtle runtime invariants enforced directly in `src/vessel.ts` and covered by [`tests/essence.test.ts`](./tests/essence.test.ts):
- **Zero TOCTOU:** `evolve()` clones `params.blueprint` once into `stagedBp` before any checks; `preBootGate` inspects a clone of `stagedBp` and `spawnWorker` boots from `stagedBp`, so mutating the caller's object during async verification cannot boot unverified code.
- **Zero post-shutdown resurrection:** `shutdown()` aborts an internal `AbortController` combined with any caller `AbortSignal`, so a pending `preBootGate` (for Gen 0 or a candidate) or in-flight `spawnWorker` never leaves a live Worker behind after `shutdown()`.

---

## 5. Proof-Carrying Reflection: The 2×2 Allocator Matrix

In [`examples/allocator/`](./examples/allocator/demo.ts), a live Worker module evolves `proto:allocator` directly through ordinary `cap.call("evolve", ...)` with inline `lang: "ts"` source and `meta: { proofDfy }`. The host's `preBootGate` verifies three immutable obligations (`Boundedness`, `BudgetCap`, and the 2-safety hyperproperty `Resource Monotonicity`), while `shadowGate` checks empirical fairness and utilization:

| Candidate (proposed via ordinary `evolve`) | `preBootGate` (Formal Dafny) | `shadowGate` (Empirical Fairness) | Outcome |
|---|---|---|---|
| **All-zeros** (`[0,0,0]`) | **PASS** (all 3 obligations) | **FAIL** (starves everyone) | `rejected_shadow` — Gen 0 stays active |
| **Hybrid (`budget < 6` greedy, `>= 6` equal)** | **FAIL** (`ProveMonotonic`: `[5,0,0]` → `[2,2,2]`) | *(passes all 3 empirical probes!)* | `rejected_preboot` — **no Worker booted** |
| **Axiom smuggler** (`assume false`) | **FAIL** (`audit_dfy` before Dafny) | — | `rejected_preboot` — **no Worker booted** |
| **Broken unreferenced lemma** (`assert 1 == 2`) | **FAIL** (`--verify-included-files`) | — | `rejected_preboot` — **no Worker booted** |
| **LLM-authored `equal-share-v3`** | **PASS** (0 errors, 0 assumes) | **PASS** (`[4,4,4]`, `[2,4,4]`, `[2,2,2,2]`) | **Committed live**; Session 1 survives; clean rollback to Gen 0 |

Two findings from the recorded live LLM trial (preserved on branch `pcc-allocator`):
1. **Proof evolution:** Across 3 attempts, the LLM kept its TypeScript implementation byte-for-byte identical and evolved only its *proof* (`ProveMonotonic` timeout → `Lemma_FloorDivMonotonic` timeout → contradiction proof admitted).
2. **Formal soundness ≠ complete utility:** `equal-share-v3` maximizes the minimum allocation mathematically, yet on `[1, 1, 10]` with budget `12` it returns `[1, 1, 4]` (leaving 6 units unallocated vs. greedy `[1, 1, 10]`). Verification enforces non-negotiable invariants; what counts as *improvement* remains a separate question.

### Honest Trusted Computing Base (TCB)

Running the exact verified inline TypeScript inside Node 24 removes manual JS↔Dafny porting drift, **not** the full translation gap. The TCB still includes:
- Semantic correspondence between Node 24 JS/IEEE-754 numbers (`|n| <= 2^53 - 1`) and LemmaScript's unbounded Dafny `int`/`seq<int>` translation (`lsc gen` / `lsc gen-check`).
- Dafny, Z3, and the static TS/Dafny purity/axiom audit in `examples/allocator/proof-gate.ts`.
- Node 24 Worker Thread isolation and the host control plane in `src/vessel.ts`.

---

## 6. What Was Deliberately Cut from `main`

To keep the essence completely vettable, `essence` removes everything belonging to an application rather than the reflective kernel:
- Scripted `mock-llm.ts`, OpenAI `api-llm.ts`, `core-agent.ts`, `basic-tools.ts`, `self-mod.ts` hardcoded compactor scenarios, `blueprints.ts` duplicated JS strings, and the interactive REPL (`demo/chat.ts`).
- Virtual filesystem `notes`, declarative `shadowCheck` DSL, and duplicate runtime wrappers (`worker-driver.ts` + `log.ts` collapsed cleanly into `vessel.ts`).
- Separate `keel.ts` + `protocols.ts` split and 10-file Quint/negative-control sprawl (unified into one `src/kernel.ts`, one `proofs/src/kernel.dfy`, and one `specs/kernel.qnt`).
- The bespoke `submit_allocator` tool, temp-file `filePath` staging, and outer host loop from `pcc-allocator` (replaced by native `preBootGate` + inline `lang: "ts"` + `meta.proofDfy` through ordinary `evolve`).

All prior branches remain intact (`main`, `dev`, `pcc-allocator`, `fix/pre-boot-admission`).

---

## 7. Verification Commands

```bash
npm run verify      # typecheck + lsc gen-check + dafny verify + quint run + core tests + allocator 2x2 tests
npm run demo        # run the proof-carrying allocator demo end-to-end
```
