# Theseus

> **A laboratory for reasonable reflection, exploring how a live system can modify its own behavior while preserving mechanically checked invariants, and what additional evidence should govern the admission and reversal of modifications.**

Theseus is a small, verified microkernel for live self-modification built with [LemmaScript](https://github.com/midspiral/LemmaScript) (Dafny), [lemmascript-quint](https://github.com/midspiral/lemmascript-quint) (Quint / TLC), and Node.js 24 Worker Threads.

Its architecture stands on five concepts — independent of LLMs or any specific agent loop:

- **Protocols** describe *what* can change (`unique` or priority-`ordered` extension points).
- **Generations** give every change an immutable identity (`Blueprint` + `GenRecord`).
- **Admission gates** determine *when* evidence is required (`preBootGate` before Worker boot; `shadowGate` inside an isolated shadow Worker before commit), while the application decides *what* constitutes evidence.
- **Capabilities** constrain authority monotonically (no unheld capability, never `cap:root`).
- **Pinning and rollback** preserve continuity and recovery (Read-Copy-Update (RCU) step pinning, split-phase async reclamation, and unbrickable rollback falling back to Generation 0).

---

## 1. The Whole Codebase (20-Minute Audit Map)

| Layer | File | Lines | Role |
|---|---|---:|---|
| **Verified Kernel** | [`src/kernel.ts`](./src/kernel.ts) | 465 | Single LemmaScript file defining all 5 verified laws (open protocols, monotone caps, two-gate origin-bound swaps, RCU pinning/rollback, live effect authorization). |
| | [`src/kernel.contracts.qnt`](./src/kernel.contracts.qnt) | 299 | Auto-generated Quint contracts lowered from `src/kernel.ts` by `lemmascript-quint`. |
| **Runtime** | [`src/types.ts`](./src/types.ts) | 94 | `Blueprint`, `ModuleBundle` (inline JS, inline erasable `lang: "ts"`, or `filePath`, plus host-only opaque `meta`), `CapProxy`, and `VesselOptions`. |
| | [`src/worker.mjs`](./src/worker.mjs) | 153 | Node 24 Worker Thread entrypoint with `stripTypeScriptTypes` for inline erasable TypeScript, export verification at boot, and cancellation bridging. |
| | [`src/vessel.ts`](./src/vessel.ts) | 865 | Protected host control plane, durable session state cells, Worker Thread isolation, TOCTOU-free staged snapshots, and shutdown-safe async gates. |
| **Formal Proofs & Model** | [`proofs/src/kernel.dfy`](./proofs/src/kernel.dfy) | 571 | Unbounded Dafny proof of `src/kernel.ts` (**68 verified, 0 errors, 0 assumes**, enforced via `lsc gen-check`). |
| | [`specs/kernel.qnt`](./specs/kernel.qnt) | 362 | Contract-linked transition-system model verifying **7 global safety invariants** (exhaustively checked in TLC). |
| | `specs/bug_*.qnt` (3 files) | 116 | Negative controls proving `OriginAuthorizedCommitInv`, `TwoGateAdmissionInv`, and `RcuPinningInv` catch real bugs in both Quint simulation and TLC. |
| **Motivating Example** | [`examples/allocator/obligation.dfy`](./examples/allocator/obligation.dfy) | 56 | Immutable host proof obligations for `proto:allocator` (Boundedness, Budget Conservation, 2-Safety Resource Monotonicity). |
| | [`examples/allocator/proof-gate.ts`](./examples/allocator/proof-gate.ts) | 269 | Application `preBootGate` (export binding, Gen 0 shell pinning, `lsc gen`, `lsc gen-check`, zero-axiom audit, `dafny verify --verify-included-files`) + `shadowGate` (empirical fairness). |
| | [`examples/allocator/candidates.ts`](./examples/allocator/candidates.ts) | 450 | Gen 0 greedy, 2×2 controls (all-zeros, non-monotonic hybrid `< 6`, axiom smuggler, broken unreferenced lemma), and verbatim LLM-authored `equal-share-v3`. |
| | [`examples/allocator/demo.ts`](./examples/allocator/demo.ts) | 219 | Deterministic demo (no LLM): the Worker logs outcomes to `history`, detects starvation, and initiates `cap.call("evolve", ...)` across a pre-seeded candidate repertoire (inline `lang: "ts"` + `meta.proofDfy`). |
| **Verification** | [`tests/core.test.ts`](./tests/core.test.ts) | 468 | 9 core runtime, concurrency & security tests. |
| | [`tests/kernel_mbt.test.ts`](./tests/kernel_mbt.test.ts) | 425 | Live Quint MBT conformance against real Node 24 Workers (40 traces, 991 steps, origin-bound swaps & live `cell.set` probes). |
| | [`tests/allocator.test.ts`](./tests/allocator.test.ts) | 162 | End-to-end proof-carrying allocator 2×2 matrix, export-binding security, shell pinning, and self-reflective evolution. |
| | [`scripts/verify.mjs`](./scripts/verify.mjs) | 183 | Single verification runner (`typecheck`, `dafny`, `quint`, `tlc`, `mutate`, `mbt`, `core`, `allocator`). |

**Core runtime (`src/` excluding generated contracts):** 1,577 lines across 4 files.

**Reading order (20 minutes):**
1. [`src/kernel.ts`](./src/kernel.ts) — every safety guard lives here as pure TypeScript.
2. [`src/types.ts`](./src/types.ts), [`src/worker.mjs`](./src/worker.mjs), [`src/vessel.ts`](./src/vessel.ts) — `boot()`, `evolve()`, `runStep()`, `rollback()`, `reclaimGeneration()`, `handleCapCall()`.
3. [`proofs/src/kernel.dfy`](./proofs/src/kernel.dfy) and [`specs/kernel.qnt`](./specs/kernel.qnt) — unbounded Dafny proofs + contract-linked Quint/TLC model.
4. [`examples/allocator/`](./examples/allocator/demo.ts) — proof-carrying reflection built purely as an application over `preBootGate` + `shadowGate`.

---

## 2. Two-Gate Admission Lifecycle & Five Verified Laws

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

| Law | Kernel Predicates (`src/kernel.ts`) | Formal Guarantee (Dafny + Quint / TLC) |
|---|---|---|
| **1. Open Protocols & Soundness** | `generationValid`, `resolveProtocol`, `retractOwnerProtocols`, `retractOwnerContribs` | Unique IDs, valid references, `"unique"` cardinality `<= 1`, deterministic descending priority sort (`Theorem_ResolveProtocolSortedAndCount`), clean owner retraction. |
| **2. Monotone Authority** | `capsSafe`, `moduleCapsSafe` | Proposer must hold `cap:evolve`; no candidate module may request `cap:root` or any unheld capability. |
| **3. Two-Gate Origin-Bound Admission** | `canStage`, `canBeginShadow`, `canCommit`, `canAbortSwap` | Fresh `baseGenId === activeGenId`, authorized origin rechecked at commit (`OriginAuthorizedCommitInv`, negative control `bug_aborted_commit.qnt`), **`preBootPassed` required before shadow boot** (`Theorem_NoShadowWithoutPreBoot`, `TwoGateAdmissionInv`, negative control `bug_skip_preboot.qnt`). |
| **4. RCU Pinning & Unbrickable Rollback** | `canStartStep`, `canRollback`, `nextRollbackAnchor`, `canBeginReclaim`, `canFinishReclaim` | At most 1 step per session (`SessionExclusionInv`), in-flight steps stay pinned (`RcuPinningInv`, negative control `bug_no_rcu.qnt`), split-phase reclamation never reclaims Gen 0, active, rollback anchor, swap candidate, or pinned gens (`Theorem_NoReclaimWhilePinnedOrProtected`, `ActiveLiveInv`, `UnbrickableRollbackInv`). |
| **5. Effect Authorization & Shadow Taint** | `canApplyLiveEffect`, `childIsShadow` | Live durable cell writes require an active, unfenced, non-shadow invocation on a sound live committed generation; shadow taint is sticky across child invocations (`NoUnauthorizedEffectInv`). |

Runtime guarantees additionally tested in [`tests/core.test.ts`](./tests/core.test.ts):
- **TOCTOU-free staging:** `evolve()` clones `params.blueprint` once into `stagedBp`; `preBootGate` inspects a clone of `stagedBp` and `spawnWorker` boots from `stagedBp`.
- **Shutdown safety:** `shutdown()` aborts an internal `AbortController` combined with any caller `AbortSignal`, preventing pending `preBootGate` or `spawnWorker` calls from resurrecting Workers.
- **Failed bootstrap & clone-error isolation:** a failed `boot()` leaves `gen0.committed = false` and `gen0.preBootPassed = false`; non-cloneable `runStep` payloads settle cleanly without wedging sessions.

---

## 3. Motivating Example: Self-Reflective Proof-Carrying Allocator

In [`examples/allocator/`](./examples/allocator/demo.ts), the host seeds a fixed candidate repertoire in Session 1 state (four negative controls plus the verbatim LLM-authored `equal-share-v3` from a separate live synthesis run) and then sends only ordinary allocation workloads (`runAndReflect`). Inside the Worker, `agent` logs each outcome in its durable `history` cell, detects starvation on its own result (`[10, 10, 10], 12 -> [10, 2, 0]` under Gen 0 greedy), and initiates evolution itself via `cap.call("evolve", ...)` — proposing candidates from that repertoire with inline `lang: "ts"` source and `meta.proofDfy` until both host gates admit one. No LLM runs during this deterministic demo.

`src/` knows **nothing** about proofs, Dafny, or allocators. The application attaches two host gates:
1. **`preBootGate`** verifies `exportName === "allocate"`, pins non-allocator modules to Gen 0 (so `agent` cannot rewrite its own shell to bypass `proto:allocator`), and runs `lsc gen`, `lsc gen-check`, static purity/zero-axiom audit, and `dafny verify --verify-included-files` against immutable [`obligation.dfy`](./examples/allocator/obligation.dfy) (Boundedness, Budget Conservation, and the 2-safety hyperproperty **Resource Monotonicity**) *before* any Worker boots.
2. **`shadowGate`** checks empirical fairness and budget utilization inside the isolated shadow Worker.

| Candidate (proposed via `cap.call("evolve")`) | `preBootGate` (Formal Dafny) | `shadowGate` (Empirical Fairness) | Outcome |
|---|---|---|---|
| **All-zeros** (`[0,0,0]`) | **PASS** (all 3 obligations) | **FAIL** (starves everyone) | `rejected_shadow` — Gen 0 stays active |
| **Hybrid (`budget < 6`)** (`[5,0,0]` → `[2,2,2]`) | **FAIL** (`ProveMonotonic` refuted) | *(passes all 3 empirical probes!)* | `rejected_preboot` — **no Worker booted** |
| **Axiom smuggler / broken helper / export spoof / shell tamper** | **FAIL** (audit / `--verify-included-files` / binding / shell pin) | — | `rejected_preboot` — **no Worker booted** |
| **Verbatim LLM-authored `equal-share-v3`** | **PASS** (0 errors, 0 assumes) | **PASS** (`[4,4,4]`, `[2,4,4]`, `[2,2,2,2]`) | **Committed live**; Turn 2 runs fair with 0 evolutions; rollback restores Gen 0 |

Both `sourceTs` and `proofDfy` of `equal-share-v3` are preserved verbatim from a recorded live LLM synthesis trial, where the model kept its TypeScript byte-for-byte identical across 3 attempts and evolved only its *proof*. On `[1, 1, 10]` with budget `12`, it allocates `[1, 1, 4]` (leaving 6 units unused vs. greedy `[1, 1, 10]`) — illustrating that formal soundness and empirical utility remain distinct questions.

---

## 4. Verification Summary & Quick Start

Requires Node.js 24+, Dafny 4.11+, Quint 0.32+, and sibling checkouts of `../LemmaScript` and `../lemmascript-quint` (or `LEMMASCRIPT_ROOT` / `LEMMASCRIPT_QUINT_ROOT`).

```bash
npm run verify       # typecheck + Dafny (68 VCs) + Quint (+ 3 negative controls) + live MBT + core tests + allocator suite
npm run demo         # run the self-reflective proof-carrying allocator demo
npm run verify:tlc   # exhaustive TLC model checking + 3 TLC negative controls (requires Java)
```

| Stage | Scope | Result |
|---|---|---|
| `npm run typecheck` | Strict TypeScript across `src/`, `examples/`, `tests/` | 0 errors |
| `npm run verify:dafny` | `lsc gen-check` + axiom-free check + `dafny verify proofs/src/kernel.dfy` | **68 verified, 0 errors** |
| `npm run verify:quint` | `lemmascript-quint check` + 400-trace Quint sim + 3 negative controls | Pass + 3/3 violations caught |
| `npm run verify:tlc` | Exhaustive TLC on `specs/kernel.qnt` + 3 TLC negative controls | **20.5M states / 2.82M distinct, 0 errors** + 3/3 violations caught |
| `npm run test:mbt` | Live Quint MBT driving real Node 24 Workers (origin-bound swaps + `cell.set`) | **40 traces, 991 steps, 55 live `cell.set` probes** |
| `npm run test:core` | Pre-boot, TOCTOU, shutdown, concurrent/failed boot, clone errors, stale/aborted origin, RCU | **9/9 passed** |
| `npm run test:allocator` | Real `lsc` + Dafny `--verify-included-files` + Node 24 Workers (2×2 matrix + security + reflection) | Passed |

---

## 5. Trusted Computing Base (TCB)

Running the exact verified TypeScript in Node 24 eliminates manual JS↔Dafny porting drift, **not** the translation gap. The TCB includes:
- **LemmaScript's translation and modeling assumptions (`lsc gen` / `lsc gen-check`):** LemmaScript verifies a value-oriented mathematical model (e.g., unbounded `int` and immutable values) rather than full ECMAScript/IEEE-754 semantics — see [LemmaScript `MODEL.md`](https://github.com/midspiral/LemmaScript/blob/main/MODEL.md) for the exact discrepancies and ongoing limitations.
- **Verification and audit tooling:** Dafny, Z3, Quint, TLC, and the application-level static purity/axiom audit in [`examples/allocator/proof-gate.ts`](./examples/allocator/proof-gate.ts).
- **Runtime and host control plane:** Node 24 Worker Thread isolation and [`src/vessel.ts`](./src/vessel.ts).

See [`TUTORIAL.md`](./TUTORIAL.md) for a step-by-step code walkthrough and three concrete execution traces.
