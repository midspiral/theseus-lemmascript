# Theseus

> **A laboratory for reasonable reflection, exploring how a live system can modify its own behavior while preserving mechanically checked invariants, and what additional evidence should govern the admission and reversal of modifications.**

Theseus is a small, verified reflective microkernel built with [LemmaScript](https://github.com/midspiral/LemmaScript) (Dafny), [lemmascript-quint](https://github.com/midspiral/lemmascript-quint) (Quint / TLC), and Node.js 24 Worker Threads. Its architecture is independent of LLMs or any specific agent loop:

- **Protocols** describe *what* can change (`unique` or priority-`ordered` extension points).
- **Generations** give every change an immutable identity (`Blueprint` + `GenRecord`).
- **Admission gates** determine *when* evidence is required (`preBootGate` before Worker boot; `shadowGate` inside an isolated shadow Worker before commit), while the application decides *what* constitutes evidence.
- **Capabilities** constrain authority monotonically (no unheld capability, never `cap:root`).
- **Pinning and rollback** preserve continuity and recovery (RCU step pinning, split-phase async reclamation, and unbrickable rollback falling back to Generation 0).

---

## Architecture (4 Source Files, 1,569 Lines)

| File | Lines | Role |
|---|---:|---|
| [`src/kernel.ts`](./src/kernel.ts) | 465 | Verified LemmaScript microkernel: open-protocol soundness & resolution, monotone capability non-escalation, two-gate swap guards (`preBootPassed` required before shadow boot), RCU pinning/rollback, and live effect authorization. |
| [`src/types.ts`](./src/types.ts) | 94 | `Blueprint`, `ModuleBundle` (inline JS, inline erasable `lang: "ts"`, or `filePath`, plus host-only opaque `meta`), `CapProxy`, and `VesselOptions`. |
| [`src/worker.mjs`](./src/worker.mjs) | 153 | Node 24 Worker Thread entrypoint with `stripTypeScriptTypes` for inline erasable TypeScript, export verification at boot, and cancellation bridging. |
| [`src/vessel.ts`](./src/vessel.ts) | 857 | Protected host control plane, durable session state cells, Worker Thread isolation, TOCTOU-free immutable staged snapshots, and shutdown-safe async admission gates. |

---

## Motivating Example: Self-Reflective Proof-Carrying Allocator

In [`examples/allocator/`](./examples/allocator/demo.ts), a live Worker module runs an open `proto:allocator` protocol and inspects its own durable `history` cell. When it observes starvation (`[10, 10, 10], 12 -> [10, 2, 0]` under Gen 0 greedy), it autonomously proposes replacements via ordinary `cap.call("evolve", ...)` with inline `lang: "ts"` source and `meta.proofDfy`.

The host attaches two independent gates — while `src/` knows **nothing** about proofs, Dafny, or allocators:
1. **`preBootGate`** verifies `exportName === "allocate"` and runs `lsc gen`, `lsc gen-check`, static purity/zero-axiom audit, and `dafny verify --verify-included-files` against immutable [`obligation.dfy`](./examples/allocator/obligation.dfy) (Boundedness, Budget Conservation, and the 2-safety hyperproperty **Resource Monotonicity**) *before* any Worker boots.
2. **`shadowGate`** runs empirical fairness and utilization probes inside the isolated shadow Worker.

| Candidate (self-proposed via `evolve`) | `preBootGate` (Formal Dafny) | `shadowGate` (Empirical Fairness) | Outcome |
|---|---|---|---|
| **All-zeros** (`[0,0,0]`) | **PASS** (all 3 obligations) | **FAIL** (starves everyone) | `rejected_shadow` |
| **Hybrid (`budget < 6`)** (`[5,0,0]` → `[2,2,2]`) | **FAIL** (`ProveMonotonic` refuted) | *(passes all 3 empirical probes!)* | `rejected_preboot` (no Worker booted) |
| **Axiom smuggler / broken helper / export spoof** | **FAIL** (audit / `--verify-included-files` / binding) | — | `rejected_preboot` (no Worker booted) |
| **Verbatim LLM-authored `equal-share-v3`** | **PASS** (0 errors, 0 assumes) | **PASS** (`[4,4,4]`, `[2,4,4]`, `[2,2,2,2]`) | **Committed live**; rollback restores Gen 0 |

The winning `equal-share-v3` implementation and Dafny proof are preserved verbatim from a recorded live LLM trial (branch `pcc-allocator`), where the model kept its TypeScript byte-for-byte identical across 3 attempts and evolved only its *proof*. On `[1, 1, 10]` with budget `12`, it allocates `[1, 1, 4]` (leaving 6 units unused vs. greedy `[1, 1, 10]`) — illustrating that formal soundness and empirical utility remain distinct questions.

---

## Verification Evidence

| Layer | Artifact | Verified Result |
|---|---|---|
| **Unbounded proofs** | [`proofs/src/kernel.dfy`](./proofs/src/kernel.dfy) | **68 verified, 0 errors**, axiom-free (`lsc gen-check` enforced) |
| **Contract correspondence** | [`src/kernel.contracts.qnt`](./src/kernel.contracts.qnt) | Generated from `src/kernel.ts` via `lemmascript-quint check` |
| **Transition-system safety** | [`specs/kernel.qnt`](./specs/kernel.qnt) | **7 safety invariants** (`TwoGateAdmissionInv`, `OriginAuthorizedCommitInv`, `ActiveLiveInv`, `UnbrickableRollbackInv`, `RcuPinningInv`, `SessionExclusionInv`, `NoUnauthorizedEffectInv`) — **21,830,936 states / 2,985,057 distinct states** checked exhaustively in TLC (depth 31, 0 errors) |
| **Negative controls** | `specs/bug_*.qnt` (3 specs) | `bug_aborted_commit`, `bug_skip_preboot`, `bug_no_rcu` — all 3 caught in both Quint sim and TLC |
| **Live conformance MBT** | [`tests/kernel_mbt.test.ts`](./tests/kernel_mbt.test.ts) | **40 traces, 980 steps** driving real Node 24 Workers across all 14 actions, 0 state repair |
| **Runtime & security suite** | [`tests/essence.test.ts`](./tests/essence.test.ts) | **7/7 passing** (pre-boot blocking, TOCTOU, shutdown resurrection, failed bootstrap, non-cloneable payload, stale origin, RCU + rollback + inline TS retraction) |
| **Proof-carrying allocator** | [`tests/allocator.test.ts`](./tests/allocator.test.ts) | Real `lsc` + Dafny `--verify-included-files` + Node 24 Workers (2×2 matrix, export-binding security, self-reflective evolution) |

---

## Quick Start

Requires Node.js 24+, Dafny 4.11+, Quint 0.32+, and sibling checkouts of `../LemmaScript` and `../lemmascript-quint` (or `LEMMASCRIPT_ROOT` / `LEMMASCRIPT_QUINT_ROOT`).

```bash
npm run verify       # typecheck + Dafny (68 VCs) + Quint (+ 3 negative controls) + live MBT + core tests + allocator suite
npm run demo         # run the self-reflective proof-carrying allocator demo
npm run verify:tlc   # exhaustive TLC model checking (21.8M states) + 3 TLC negative controls (requires Java)
```

---

## Trusted Computing Base (TCB)

Running the exact verified TypeScript in Node 24 eliminates manual JS↔Dafny porting drift, **not** the entire translation gap. The TCB includes:
- Semantic correspondence between Node 24 JS/IEEE-754 numbers (`|n| <= 2^53 - 1`) and LemmaScript's unbounded Dafny `int`/`seq<int>` translation (`lsc gen` / `lsc gen-check`).
- Dafny, Z3, Quint, TLC, and the application-level static purity/axiom audit in `examples/allocator/proof-gate.ts`.
- Node 24 Worker Thread isolation and the host control plane in `src/vessel.ts`.

---

## Documentation

- [`ESSENCE.md`](./ESSENCE.md) — 20-minute top-to-bottom audit map, exact line counts, and design rationale.
- [`TUTORIAL.md`](./TUTORIAL.md) — Code walkthrough, three execution traces, and guide to writing custom proof-carrying admission gates.
- [`RETROSPECTIVE.md`](./RETROSPECTIVE.md) — Lessons learned while co-evolving the runtime and formal specifications.
