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

## Run

```bash
node --test tests/noninterference.test.ts
node examples/noninterference/demo.ts
```
