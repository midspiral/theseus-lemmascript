# Non-Interference and Reflective Non-Interference

This example runs on untouched `src/` (no kernel changes). It applies Theseus's two-gate admission model (`preBootGate` + `shadowGate`) to information-flow confidentiality, then investigates a question specific to self-modifying systems: if every generation satisfies non-interference individually, under what conditions does the evolving system satisfy non-interference across a trace?

---

## Model

A store holds records represented as parallel arrays `(tags, secrets, values)` for a single public observer with a binary public/secret classification. Projecting out every secret record produces the store's `PublicView` (`PublicTags`, `PublicValues` in [`root.dfy`](./root.dfy)). Two stores are low-equivalent (`LowEq`) when they have the same `PublicView`, regardless of how many secret records are inserted, deleted, reordered, or modified.

A query function satisfies 2-safety non-interference when any two low-equivalent stores yield the same output for the same query `(queryTag, minValue)`.

---

## 1. Per-Generation Non-Interference and Specification Ratcheting

Single-run checks and empirical tests do not catch relational leaks. For example, `leak-bounded-scan` scans at most the first 4 records and returns matching public values:

- It never returns a secret value, so it satisfies its pointwise obligation.
- It passes every empirical utility probe in `shadowGate`, because the probe stores have length at most 4.
- On two low-equivalent stores, prepending 4 secret records pushes a public match past index 4, changing `[10]` to `[]`.

A second candidate, `leak-secret-lockdown`, returns `[]` whenever any secret record shares `queryTag`. Both candidates pass all empirical probes and their own pointwise Dafny proofs, and fail specifically on `RootObligation.Relational` at `preBootGate` before any Worker boots.

| Candidate | `preBootGate` (Dafny) | `shadowGate` (Utility probes) | Outcome |
|---|---|---|---|
| Gen 0 (`deny-all`, `P0`) | Pass (`[] == []`) | Fail (0 hits) | `rejected_shadow` when re-proposed |
| `leak-secret-lockdown` (`P0`) | Fail (`Relational` only) | Pass | `rejected_preboot` (0 Workers booted) |
| `leak-bounded-scan` (`P0`) | Fail (`Relational` only) | Pass | `rejected_preboot` (0 Workers booted) |
| `first-match` (`P1`) | Pass (`P1 ==> P0`) | Pass | Committed; returns `[10]` on `[10, 25]` |
| `complete` (`P1` → `P2`) | Pass (`P2 ==> P1 ==> P0`) | Pass | Committed; byte-identical TS & proof across `P1` and `P2` |

The specification ratchet evolves along two axes: confidentiality remains fixed at immutable root `P0`, while utility strengthens monotonically from `P0` (may return `[]`) to `P1` (must return at least one matching public value when one exists) to `P2` (must return every matching public value). Under `P2`, `first-match` and downgrades back to `P1` are rejected at `preBootGate`; host `rollback()` to `P1` allows `first-match` to be re-admitted, changing `[10, 25]` back to `[10]`.

---

## 2. Trace-Level Non-Interference Under Reflection

Verifying each generation in isolation does not guarantee non-interference for the evolving system. Under an underspecified contract such as `P0` or `P1`, multiple observationally distinct implementations are admissible (for example, `deny-all` and `complete`). The choice of which verified implementation becomes active is itself part of the state and can transmit secrets across steps.

[`reflective_composition.dfy`](./reflective_composition.dfy) models a fixed catalog of policies, a reflection trigger, and an admission gate over arbitrary finite traces (34 verified, 0 errors, axiom-free):

1. **Sufficiency (`Theorem_ReflectiveTraceNonInterference`):** If every policy in the catalog satisfies non-interference, the reflection trigger satisfies non-interference, and the admission gate is low-observable, then low-equivalent input traces produce identical public output traces and identical policy-index trajectories.
2. **Trigger non-interference cannot be dropped in general (`Theorem_PerGenNI_Insufficient`):** Even when both `deny-all` and `complete` are proved non-interfering and the gate always admits, a trigger that upgrades when `|tags| > 3` causes low-equivalent 2-step traces to produce `[[], []]` vs. `[[], [10]]`.
3. **Low-observable admission cannot be dropped in general (`Theorem_SecretGate_Insufficient`):** Even when every policy and the reflection trigger are proved non-interfering, a gate whose only authority is to defer upgrades while a secret is present still leaks across steps:

| Step / State | Execution A (no initial secret) | Execution B (secret on step 1 only) |
|---|---|---|
| Initial policy | `deny-all` | `deny-all` |
| Step 1 output | `[]` | `[]` |
| Upgrade to `complete` | Admitted | Deferred |
| Step 2 input | `[pub: 10]` | `[pub: 10]` (identical; secret absent) |
| Step 2 output | `[10]` | `[]` |
| Final active policy | `complete` | `complete` |

Both executions start on `deny-all`, end on `complete`, and receive the same input on step 2 after the secret is gone, yet produce different outputs because of when evolution was admitted.

[`reflective.ts`](./reflective.ts) and [`tests/reflective_noninterference.test.ts`](../../tests/reflective_noninterference.test.ts) reproduce all three results on Node 24 Workers by gating both `proto:query-policy` and `proto:reflection-policy` (`decideNextPolicy`, checked by [`trigger_harness.dfy`](./trigger_harness.dfy)).

---

## 3. Open-Ended Reflection and Specification Latitude

[`open_reflection.dfy`](./open_reflection.dfy) removes the fixed-catalog, fixed-trigger, and fixed-specification assumptions by modeling policies, specifications, and reflection strategies as arbitrary functions compared by extensional equivalence (69 verified, 0 errors, axiom-free):

1. **Open-ended composition (`Theorem_OpenReflectiveTraceNI`):** When the system can synthesize new policies, strengthen specifications monotonically, and replace its own reflection strategy, trace non-interference holds if the initial state, the strategy-update rule (`MetaStrategyNI`), and the admission gates respect both low-equivalence and extensionality — in particular, admission gates must treat extensionally equivalent proposals identically (public evidence alone does not guarantee extensionality).
2. **Second-order trigger selection (`Theorem_MetaTriggerLeak`):** Verifying every policy (`PolicyNI`) and every first-order trigger (`StrategyNI`) still leaves a channel if the decision of which verified trigger to install depends on secrets. Choosing between two individually verified triggers (`trigger-ni-to-first` vs. `trigger-ni-to-complete`) produces `[[], [], [10]]` vs. `[[], [], [10, 25]]` on low-equivalent 3-step traces.
3. **Zero-latitude specifications and maximality (`Theorem_RatchetClosesEvolutionChannel`, `Theorem_RealizableTightSpecIsMaximal`, `Theorem_P2RatchetImmune`, `Theorem_P1HasLatitude`):** The evolution channel depends on behavioral latitude in the active specification. Because `SpecImpliesNI` already entails determinism (`Lemma_SpecImpliesNI_Deterministic`), once monotone ratcheting reaches a `SpecImpliesNI` specification — proved for `P2` (`out == PublicMatches`) — every subsequent realizable strengthening is extensionally equivalent to `P2` (`Theorem_RealizableTightSpecIsMaximal`): implementation evolution remains possible, while observable specification evolution has reached its limit. Within the pure-output model, trace non-interference then holds regardless of how triggers, meta-strategies, synthesizers, or veto gates behave. `Theorem_P1HasLatitude` proves that `P1` still permits distinct answers on the same input.

[`open_reflection.ts`](./open_reflection.ts) and [`tests/open_reflection.test.ts`](../../tests/open_reflection.test.ts) exercise these results experimentally on Node 24 Workers using a fixed five-candidate catalog: demonstrating the second-order meta-trigger leak, live swaps between structurally distinct `P2`-verified implementations (`policy-complete-p2` recursive cons and `policy-complete-accum-p2` tail-recursive accumulator) under an ungated secret-peeking trigger with identical outputs, and host rollback back to `P1` experimentally re-opening the evolution channel (`[[10, 25], [10, 25]]` vs. `[[10, 25], [10]]`).

---

## Reading Guide and File Map

The formal definitions and theorems are contained in three Dafny files:

1. [`root.dfy`](./root.dfy) (82 lines) — `PublicTags`, `PublicValues`, `LowEq`, and root 2-safety non-interference.
2. [`reflective_composition.dfy`](./reflective_composition.dfy) (344 lines, 34 VCs) — fixed-catalog composition theorem and trigger / veto-gate counterexamples.
3. [`open_reflection.dfy`](./open_reflection.dfy) (708 lines, 69 VCs) — open-ended composition, second-order trigger leak, and zero-latitude specification immunity & maximality.

| Layer | Files | Role |
|---|---|---|
| Per-generation NI & ratchet | [`root.dfy`](./root.dfy), [`harness.dfy`](./harness.dfy), [`gate.ts`](./gate.ts), [`candidates.ts`](./candidates.ts), [`demo.ts`](./demo.ts) | Root `P0` and ratchet harness, `preBootGate` + `shadowGate`, candidate policies/proofs, and demo. |
| Fixed-catalog reflective NI | [`reflective_composition.dfy`](./reflective_composition.dfy), [`trigger_harness.dfy`](./trigger_harness.dfy), [`triggers.ts`](./triggers.ts), [`reflective.ts`](./reflective.ts) | Composition proof, `proto:reflection-policy` harness, trigger candidates, dual-protocol gate, and demo. |
| Open-ended reflection | [`open_reflection.dfy`](./open_reflection.dfy), [`open_reflection.ts`](./open_reflection.ts) | Open-ended theorems, tail-recursive `COMPLETE_ACCUM_P2`, meta-trigger leak, `P2` swap immunity, and rollback demo. |
| Tests | [`tests/noninterference.test.ts`](../../tests/noninterference.test.ts), [`tests/reflective_noninterference.test.ts`](../../tests/reflective_noninterference.test.ts), [`tests/open_reflection.test.ts`](../../tests/open_reflection.test.ts) | Dafny verification and live Node 24 Worker tests for all three layers. |

---

## Scope and Trust Boundary

- **Verified by Dafny (0 assumes, 0 axioms):** the abstract trace theorems (`reflective_composition.dfy`, `open_reflection.dfy`), each candidate `query` module (`harness.dfy`), and each candidate `decideNextPolicy` trigger (`trigger_harness.dfy`).
- **Trusted glue:** the Gen 0 `agent` shell connecting `proto:query-policy` and `proto:reflection-policy` to `cap.call("evolve", ...)` and the fixed public `shadowGate` are pinned to Gen 0 by `preBootGate` and are not lowered through LemmaScript.
- **Negative controls:** the live evolution-leak and `P2` swap-immunity experiments deliberately disable trigger verification (`gateTrigger: false`) to demonstrate what fails without it and what `P2` prevents even without it.
- **Modeled observations:** the theorems cover pure query outputs only; distinct extensionally equivalent implementations under `P2` may still differ in timing, memory use, or stack depth.

---

## Running the Tests and Demos

```bash
npm run test:noninterference   # Per-generation 2-safety NI, side-channel leaks, P0 -> P1 -> P2 ratchet & rollback
npm run test:reflective-ni     # reflective_composition.dfy (34 VCs) + dual-protocol live Worker tests
npm run test:open-reflection   # open_reflection.dfy (69 VCs) + meta-trigger leak, P2 swap immunity & rollback

node examples/noninterference/demo.ts
node examples/noninterference/reflective.ts
node examples/noninterference/open_reflection.ts
```
