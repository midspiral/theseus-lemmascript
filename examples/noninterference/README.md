# Proof-Carrying Non-Interference (`proto:query-policy`)

A second formal domain running on **untouched `src/`** (zero kernel edits): a record-query policy for a single public observer over records with a binary public/secret classification, governed by immutable **2-safety Non-Interference** (`LowEq(store1, store2) ==> out1 == out2`, where `LowEq` compares `PublicView` — handling insertion, deletion, reordering, or modification of arbitrary secrets).

## Why 2-Safety Verification Matters Here

| Candidate | `preBootGate` (Formal Dafny) | `shadowGate` (Empirical Utility) | Outcome |
|---|---|---|---|
| **Gen 0 (`deny-all`, `P0`)** | **Pass** (`[] == []`) | **Fail** (0 hits) | `rejected_shadow` |
| **`leak-secret-lockdown` (`P0`)** — returns `[]` if any secret matches `queryTag` | **Fail** (`NonInterference` refuted: leaks secret existence) | **Pass** *(all probes!)* | `rejected_preboot` (0 Workers booted) |
| **`leak-bounded-scan` (`P0`)** — scans only first 4 total records | **Fail** (`NonInterference` refuted: prepending 4 secrets hides public record) | **Pass** *(all probes!)* | `rejected_preboot` (0 Workers booted) |
| **`first-match` (`P1`)** — first matching public record | **Pass** (`P1 ==> P0`, locks out `deny-all`) | **Pass** | Commits, yet over-redacts `[10, 25] -> [10]` |
| **`complete` (`P1` → `P2`)** — byte-identical TS & proof | **Pass** (`P2 ==> P1 ==> P0`, zero over-redaction) | **Pass** | Commits; locks out `first-match` & `P1` until host `rollback()` |

## Non-Interference of Reflection (`proto:reflection-policy`)

Per-generation non-interference is **necessary but insufficient** for a self-modifying system: if Gen 0 (`deny-all`) and Gen 1 (`complete`) are both individually verified NI, choosing *whether* to evolve based on secret data (e.g., total record count `tags.length > 3` or secret-dependent reflection freeze) still leaks secrets across generations (`[[], []]` vs `[[], [10]]`).

[reflective_composition.dfy](reflective_composition.dfy) mechanically proves (0 assumes, 0 axioms) three results for a fixed policy catalog, trigger, and gate over arbitrary finite traces:
1. **Sufficiency (`Theorem_ReflectiveTraceNonInterference`):** Per-generation Policy NI + Reflection Trigger NI + Low-Observable Admission Gate ⟹ identical public outputs **and** identical policy-index trajectories on low-equivalent traces.
2. **Trigger NI cannot be dropped in general (`Theorem_PerGenNI_Insufficient`):** Constructive counterexample where every policy is proved NI and the gate is low-observable, yet `|tags| > 3` breaks trace NI.
3. **Low-observable gates cannot be dropped in general (`Theorem_SecretGate_Insufficient`):** Constructive counterexample where every policy *and* the trigger are proved NI, yet a secret-peeking admission gate breaks trace NI.

[reflective.ts](reflective.ts) and [tests/reflective_noninterference.test.ts](../../tests/reflective_noninterference.test.ts) reproduce all three theorems on live Node 24 Workers by gating **both** `proto:query-policy` and `proto:reflection-policy` (`decideNextPolicy`, checked by [trigger_harness.dfy](trigger_harness.dfy)) on the untouched microkernel.

*Trust boundary:* Dafny verifies the abstract trace composition theorem, every candidate `query` implementation, and every candidate `decideNextPolicy` trigger; the thin Gen 0 `agent` shell wiring those protocols to `cap.call("evolve", ...)` and the fixed public `shadowGate` are pinned to Gen 0 and audited as trusted host glue.

## Run

```bash
node --test tests/noninterference.test.ts
node --test tests/reflective_noninterference.test.ts
node examples/noninterference/demo.ts
node examples/noninterference/reflective.ts
```
