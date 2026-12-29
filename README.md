# Theseus

> **A laboratory for reasonable reflection, exploring how a live system can modify its own behavior while preserving mechanically checked invariants, and what additional evidence should govern the admission and reversal of modifications.**

Theseus is a small, verified microkernel for live self-modification built with [LemmaScript](https://github.com/midspiral/LemmaScript) (Dafny), [lemmascript-quint](https://github.com/midspiral/lemmascript-quint) (Quint / TLC), and Node.js 24 Worker Threads. For a plain-English overview of the whole repository before diving into code, start with [`STORY.md`](./STORY.md).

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
| **Runtime** | [`src/types.ts`](./src/types.ts) | 94 | `Blueprint`, `ModuleBundle` (inline JS, inline erasable `lang: "ts"`, or `filePath`, plus opaque `meta` omitted from boot `workerData`), `CapProxy`, and `VesselOptions`. |
| | [`src/worker.mjs`](./src/worker.mjs) | 153 | Node 24 Worker Thread entrypoint with `stripTypeScriptTypes` for inline erasable TypeScript, export verification at boot, and cancellation bridging. |
| | [`src/vessel.ts`](./src/vessel.ts) | 865 | Protected host control plane, durable session state cells, Worker Thread isolation, TOCTOU-free staged snapshots, and shutdown-safe async gates. |
| **Formal Proofs & Model** | [`proofs/src/kernel.dfy`](./proofs/src/kernel.dfy) | 571 | Unbounded Dafny proof of `src/kernel.ts` (**68 verified, 0 errors, 0 assumes**, enforced via `lsc gen-check`). |
| | [`specs/kernel.qnt`](./specs/kernel.qnt) | 362 | Contract-linked transition-system model verifying **7 global safety invariants** (exhaustively checked in TLC). |
| | `specs/bug_*.qnt` (3 files) | 116 | Negative controls proving `OriginAuthorizedCommitInv`, `TwoGateAdmissionInv`, and `RcuPinningInv` catch real bugs in both Quint simulation and TLC. |
| **Motivating Example** | [`examples/allocator/root.dfy`](./examples/allocator/root.dfy) + [`harness.dfy`](./examples/allocator/harness.dfy) | 104 | Immutable host root obligations (`P0`: Boundedness, Budget Conservation, 2-Safety Monotonicity) + direct ratchet harness checking `NextSpec ==> PrevSpec`, `NextSpec ==> RootObligation`, and constructive realizability. |
| | [`examples/allocator/proof-gate.ts`](./examples/allocator/proof-gate.ts) | 327 | Application `preBootGate` (export binding, Gen 0 shell pinning, spec isolation/brace-balance audit, `lsc gen`/`gen-check`, `dafny verify --verify-included-files`) + `shadowGate` (empirical fairness). |
| | [`examples/allocator/candidates.ts`](./examples/allocator/candidates.ts) | 774 | Specs (`P0 -> P1 -> P2` + adversarial specs), Gen 0 greedy, 2×2 controls (`zeros`, non-monotonic hybrid `< 6`, smuggler, broken helper), LLM-authored `equal-share-v3`, and discrete `water-fill` (byte-identical across `P1` & `P2`). |
| | [`examples/allocator/demo.ts`](./examples/allocator/demo.ts) | 256 | Deterministic demo (no LLM): implementation reflection under `P0`, waste-triggered spec ratchet `P0 -> P1`, pure spec tightening `P1 -> P2` (zero code change), anti-downgrade, and host rollback. |
| **Secondary Example** | [`examples/noninterference/`](./examples/noninterference/README.md) | 3,383 | Proof-carrying **2-safety Non-Interference** (`proto:query-policy`) + **Reflective Non-Interference** (`proto:reflection-policy`): Dafny composition & Ratchet Immunity proofs (**34 + 69 VCs**, 0 assumes) and live Worker reproductions on untouched `src/`. |
| | [`examples/observational/`](./examples/observational/README.md) | 1,368 | **Observational maximality & cost-aware ratcheting** (`proto:cost-query-policy`, `P2_Value -> P2_CostNI -> P3_FixedCost8`): unified `Theorem_ObsMaximality` (**52 VCs**, 0 assumes) and live Worker reproductions on untouched `src/`. |
| **Verification** | [`tests/core.test.ts`](./tests/core.test.ts) | 468 | 9 core runtime, concurrency & security tests. |
| | [`tests/kernel_mbt.test.ts`](./tests/kernel_mbt.test.ts) | 425 | Live Quint MBT conformance against real Node 24 Workers (40 traces, 991 steps, origin-bound swaps & live `cell.set` probes). |
| | [`tests/allocator.test.ts`](./tests/allocator.test.ts) | 223 | End-to-end 2×2 matrix, export-binding & shell-pinning security, `P0 -> P1 -> P2` ratchet, anti-downgrade, and host rollback. |
| | [`tests/noninterference.test.ts`](./tests/noninterference.test.ts) + [`reflective_noninterference.test.ts`](./tests/reflective_noninterference.test.ts) + [`open_reflection.test.ts`](./tests/open_reflection.test.ts) + [`observational.test.ts`](./tests/observational.test.ts) | 613 | Per-generation NI, dual-protocol evolution-channel leaks, veto-gate counterexample, meta-trigger leak, `P2` swap immunity, observational cost ratcheting (`P3_FixedCost8`), and rollback re-opening. |
| | [`scripts/verify.mjs`](./scripts/verify.mjs) | 206 | Single verification runner (`typecheck`, `dafny`, `quint`, `tlc`, `mutate`, `mbt`, `core`, `allocator`, `noninterference`, `reflective-ni`, `open-reflection`, `observational`). |
| **Live LLM Experiments** *(optional)* | [`experiments/llm-ratchet/`](./experiments/llm-ratchet/README.md) | 762 + 4 trials | Optional OpenAI `/v1/responses` runner (`live-ratchet.ts`) + 4 verbatim recorded trials (`P0 -> P1_LLM -> P2_LLM`); outside the core audit and not required by `npm run verify` or `npm run demo`. |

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

## 3. Motivating Example: Implementation & Specification Reflection (`P0 -> P1 -> P2`)

`src/` knows **nothing** about proofs, Dafny, specifications, or allocators. Purely as an application over `preBootGate` + `shadowGate`, [`examples/allocator/`](./examples/allocator/demo.ts) demonstrates **two levels of reflection**:

1. **Implementation reflection (under fixed root spec `P0`):** Gen 0 (`greedy`) satisfies immutable [`root.dfy`](./examples/allocator/root.dfy) (Boundedness, Budget Conservation, and the 2-safety hyperproperty **Resource Monotonicity**), but starves `[10, 10, 10], 12 -> [10, 2, 0]`. The Worker detects starvation and initiates `cap.call("evolve", ...)` across a pre-seeded repertoire:
   - **All-zeros** passes formal `P0`, fails empirical fairness (`shadowGate`).
   - **Hybrid (`budget < 6`)** passes *all three* empirical fairness probes, but fails formal monotonicity (`[5,0,0] -> [2,2,2]`) at `preBootGate` before any Worker boots.
   - **LLM-authored `equal-share-v3`** passes both gates and commits — fixing starvation (`[4,4,4]`), yet exposing a new flaw on `[1, 1, 10], 12 -> [1, 1, 4]` (**6 units of budget wasted** while still satisfying `P0`!).

2. **Specification reflection (ratcheting `P0 -> P1 -> P2`):** A running system can voluntarily **tighten the standard imposed on all future replacements** while remaining mechanically unable to weaken it. Before booting any Worker, [`harness.dfy`](./examples/allocator/harness.dfy) checks directly that:
   - `NextSpec ==> PrevSpec` and `NextSpec ==> RootObligation` (**monotone strengthening**, discharged directly in the immutable host harness), and
   - `allocate` satisfies `NextSpec` on all valid inputs (**constructive realizability**, ruling out vacuous `false`).

| Spec Level | Formal Obligation (`preBootGate`) | `greedy` | `equal-share-v3` | `water-fill` |
|---|---|---|---|---|
| **`P0` (Root, immutable)** | Bounded + BudgetCap + Monotonic (2-safety) | Pass | Pass | Pass |
| **`P1` (Ratchet 1)** | `P0` + **Work Conservation** (`Sum(a) == min(b, Sum(r))`) | Pass *(fails `shadowGate`: starves)* | **Fail** *(wastes 6)* | Pass |
| **`P2` (Ratchet 2)** | `P1` + **Max-Min EF1 Fairness** (`a[i] < r[i] ==> a[j] <= a[i] + 1`) | **Fail** | **Fail** | Pass |

The punchline happens between **`P1` and `P2`**, where **`water-fill` has byte-identical TypeScript source and Dafny proof** — only the future contract changes:

| Proposal | Result | Why |
|---|---|---|
| `water-fill` under `P1` | **Accepted** | `P1 ==> P0`, `water-fill` proves `P1`, passes `shadowGate` |
| *Identical* `water-fill` under `P2` | **Accepted** | `P2 ==> P1 ==> P0`; fairness is now a proved universal obligation |
| *Identical* `water-fill` back under `P1` | **Rejected** (`preBootGate`, 0 Workers booted) | Downgrade: `P1` does not imply active `P2` |
| Host `rollback()` to `P1`, then resubmit `P1` | **Accepted** | Only the host operator can step back to an earlier spec (still anchored to Root `P0`) |

*(No LLM runs during this deterministic demo; the host seeds candidate repertoires in Session 1 state and initiates `P2` tightening explicitly to exercise the metalevel mechanism. See Section 5 below for live LLM trials where the model discovers and formalizes the missing specifications itself.)*

---

## 4. Secondary Example: Non-Interference and Reflective Non-Interference

Running on untouched `src/`, [`examples/noninterference/`](./examples/noninterference/README.md) applies Theseus to 2-safety non-interference for a record-query policy (`proto:query-policy`) and self-modification trigger (`proto:reflection-policy`):

- **Per-generation 2-safety NI and ratcheting (`P0 -> P1 -> P2`):** Two relational leaks (`leak-secret-lockdown`, `leak-bounded-scan`) pass all empirical utility probes and their pointwise proofs, yet fail `RootObligation.Relational` at `preBootGate` before any Worker boots. Confidentiality stays fixed at `P0` while utility ratchets from `P0` to `P2`.
- **Trace-level reflective NI ([`reflective_composition.dfy`](./examples/noninterference/reflective_composition.dfy), 34 verified, 0 errors):** Proves that per-generation policy NI, trigger NI, and low-observable admission gates suffice for trace non-interference over a fixed catalog, and gives counterexamples showing neither trigger NI nor low-observable gates can be dropped in general (even a veto-only gate can transmit a transient secret via *when* evolution is deferred).
- **Open-ended reflection and specification latitude ([`open_reflection.dfy`](./examples/noninterference/open_reflection.dfy), 69 verified, 0 errors):** Generalizes to arbitrary synthesized `(policy, spec, strategy)` states under extensional equivalence, demonstrates a second-order leak across individually verified triggers, and proves that a deterministic NI specification (`P2`) eliminates output-level evolution channels and is maximal among realizable strengthenings while still allowing live swaps between structurally distinct implementations (`policy-complete-p2` ↔ `policy-complete-accum-p2`). Host `rollback()` to `P1` experimentally re-opens the channel.
- **Observational maximality and cost-aware ratcheting ([`examples/observational/`](./examples/observational/README.md), [`observational_reflection.dfy`](./examples/observational/observational_reflection.dfy), 52 verified, 0 errors):** Shows that maximality is relative to what the observer can distinguish. Refining the observation relation from pure outputs (`ObsValueEq`) to `(out, cost)` (`ObsCostEq`, bounded logical step count `<= 8`) breaks `P2` immunity and maximality: unpadded `P2` violates cost-NI, and swapping two individually cost-NI padded implementations (`cost = 8` vs. `cost = 12`) re-opens the evolution channel. Ratcheting to `P3_FixedCost8` restores immunity and maximality modulo `ObsCostEq` (proved generally via `Theorem_ObsMaximality`) while still allowing swaps between distinct 8-step implementations (`cost-pad8-rec-p3` ↔ `cost-pad8-accum-p3`).

See [`examples/noninterference/README.md`](./examples/noninterference/README.md) and [`examples/observational/README.md`](./examples/observational/README.md) for the models, counterexample tables, and reading guides.

---

## 5. Live LLM Specification-Discovery Experiments

> *For requests `[1, 1, 10]`, reducing the budget by one unit cost the last requester seven. Both outputs satisfied the rule the model had just written.*

Kept cleanly separate from `src/` and `examples/allocator/` in [`experiments/llm-ratchet/`](./experiments/llm-ratchet/README.md) (optional; no API key required for `npm run verify` or `npm run demo`), we ran **LLM-guided specification discovery from supplied counterexamples** with `gpt-6-luna` against the exact untouched `preBootGate` (`root.dfy` + `harness.dfy`) and `shadowGate`:

| Trial | Stage & Supplied Defect | Reasoning | Outcome | Key Result |
|---|---|---|---|---|
| [Stage 1](./experiments/llm-ratchet/runs/ratchet-trial-2026-12-27T03-39-59-389Z.md) | `P0 -> P1_LLM` (`[1,1,10], 12 -> [1,1,4]`) | `medium` | **Committed Gen 3** (2 attempts) | Discovered an unexpected **intermediate** spec `P1_LLM` (`Sum(requests) <= budget ==> alloc == requests`), repaired its proof on Attempt 2 with byte-identical spec & TS, and permanently locked out `equal-share-v3` under untouched `preBootGate`. |
| [Stage 2 (Run 1)](./experiments/llm-ratchet/runs/ratchet-stage2-2026-12-27T03-49-22-838Z.md) & [Run 2](./experiments/llm-ratchet/runs/ratchet-stage2-2026-12-27T03-54-41-941Z.md) | `P1_LLM -> P2_LLM` (`[1,5,10], 15 -> [1,5,5]`) | `medium` | Not admitted (17 attempts total) | **16/17** proposals discovered exact Work Conservation and **15/17** passed every empirical fairness probe, yet **11 of those 15** failed a 14,500-input behavioral & monotonicity sweep (including 1,740 adjacent-budget monotonicity violations) — all blocked by `preBootGate` before any Worker booted. |
| [Stage 2 (Run 3)](./experiments/llm-ratchet/runs/ratchet-stage2-2026-12-27T04-10-32-753Z.md) | `P1_LLM -> P2_LLM` (`[1,1,10], 11 -> [1,1,3]`) | `high` *(15 turns)* | **Committed Gen 12** (10 attempts) | Discovered exact Work Conservation (`P2_LLM`), independently invented cursor-advancing round-robin `alloc-cyclic-saturate` + forward-induction monotonicity proof (`48 verified, 0 errors, 0 assumes` in 2.6s), passed **7/7** waste regression checks (2 supplied + 5 unseen) and **4/4** anti-downgrade lockouts (including its own Stage-1 code), and supported host `rollback()` back to `P1_LLM`. |

Combining immutable Root Resource Monotonicity (`P0`) with the discovered Work Conservation obligation (`P2_LLM`) mathematically implies that every extra unit of budget benefits *exactly one* requester by *exactly one* unit until all demand is met — universally preventing budget cliffs like `12 -> 11` for all future admitted generations. *(Methodological note: Stage 2 Run 3 changed the triggering example, prompt wording, and turn limit alongside reasoning effort, so success cannot be attributed to reasoning effort alone; see [`experiments/llm-ratchet/README.md`](./experiments/llm-ratchet/README.md) for full details and reproduction commands.)*

---

## 6. Verification Summary & Quick Start

Requires Node.js 24+, Dafny 4.11+, Quint 0.32+, and sibling checkouts of `../LemmaScript` and `../lemmascript-quint` (or `LEMMASCRIPT_ROOT` / `LEMMASCRIPT_QUINT_ROOT`).

```bash
npm run verify       # typecheck + Dafny (68 VCs) + Quint (+ 3 negative controls) + live MBT + core + allocator + non-interference suites
npm run demo         # run the unified allocator & specification-ratcheting demo (P0 -> P1 -> P2)
npm run verify:tlc   # exhaustive TLC model checking + 3 TLC negative controls (requires Java)
```

| Stage | Scope | Result |
|---|---|---|
| `npm run typecheck` | Strict TypeScript across `src/`, `examples/`, `tests/`, `experiments/llm-ratchet/` | 0 errors |
| `npm run verify:dafny` | `lsc gen-check` + axiom-free check + `dafny verify proofs/src/kernel.dfy` | **68 verified, 0 errors** |
| `npm run verify:quint` | `lemmascript-quint check` + 400-trace Quint sim + 3 negative controls | Pass + 3/3 violations caught |
| `npm run verify:tlc` | Exhaustive TLC on `specs/kernel.qnt` + 3 TLC negative controls | **20.5M states / 2.82M distinct, 0 errors** + 3/3 violations caught |
| `npm run test:mbt` | Live Quint MBT driving real Node 24 Workers (origin-bound swaps + `cell.set`) | **40 traces, 991 steps, 55 live `cell.set` probes** |
| `npm run test:core` | Pre-boot, TOCTOU, shutdown, concurrent/failed boot, clone errors, stale/aborted origin, RCU | **9/9 passed** |
| `npm run test:allocator` | Real `lsc` + Dafny `--verify-included-files` + Node 24 Workers (2×2 matrix, `P0 -> P1 -> P2` ratchet, rollback) | Passed |
| `npm run test:noninterference` | 2-safety Non-Interference, side-channel leaks, `P0 -> P1 -> P2` ratchet & rollback | Passed |
| `npm run test:reflective-ni` | `reflective_composition.dfy` (**34 verified, 0 errors**) + dual-protocol live Worker evolution-leak & veto-gate tests | **2/2 passed** |
| `npm run test:open-reflection` | `open_reflection.dfy` (**69 verified, 0 errors**) + live meta-trigger leak, `P2` swap immunity & rollback re-opening | **2/2 passed** |
| `npm run test:observational` | `observational_reflection.dfy` (**52 verified, 0 errors**) + live cost leak, `P2_CostNI` channel, `P3_FixedCost8` swap immunity & rollback | **2/2 passed** |

---

## 7. Trusted Computing Base (TCB)

Running the exact verified TypeScript in Node 24 eliminates manual JS↔Dafny porting drift, **not** the translation gap. The TCB includes:
- **LemmaScript's translation and modeling assumptions (`lsc gen` / `lsc gen-check`):** LemmaScript verifies a value-oriented mathematical model (e.g., unbounded `int` and immutable values) rather than full ECMAScript/IEEE-754 semantics — see [LemmaScript `MODEL.md`](https://github.com/midspiral/LemmaScript/blob/main/MODEL.md) for the exact discrepancies and ongoing limitations.
- **Verification and audit tooling:** Dafny, Z3, Quint, TLC, and the application-level static purity/axiom audit in [`examples/allocator/proof-gate.ts`](./examples/allocator/proof-gate.ts) and [`examples/dafny-audit.ts`](./examples/dafny-audit.ts) (ordered comment stripping and `dafny audit --compare-report` over every staged Dafny file against an empty text report).
- **Runtime and host control plane:** Node 24 Worker Thread isolation and [`src/vessel.ts`](./src/vessel.ts).

See [`STORY.md`](./STORY.md) for the conceptual overview and [`TUTORIAL.md`](./TUTORIAL.md) for a step-by-step code walkthrough and four concrete execution traces.
