# Live LLM-Guided Specification Discovery (`P0 -> P1_LLM -> P2_LLM`)

> *For requests `[1, 1, 10]`, reducing the budget by one unit cost the last requester seven. Both outputs satisfied the rule the model had just written.*

An experimental case study in reasonable reflection built on **untouched `src/`** and the untouched [`examples/allocator/`](../../examples/allocator/) metalevel (`root.dfy`, `harness.dfy`, `proof-gate.ts`). Neither `src/`, `npm run verify`, nor `npm run demo` depends on this folder or on any LLM API key.

## Question

> Given a live counterexample where an implementation satisfies its current specification yet misbehaves in production, can an LLM **discover and formalize a strictly stronger specification**, synthesize a replacement implementation + zero-axiom Dafny proof, and pass Theseus's immutable metalevel (`preBootGate` + `shadowGate`) — and can it then discover the inadequacy of **its own previously discovered specification**?

Because the prompt supplies the concrete live counterexample and asks for a stronger general specification (while withholding all target formulas and algorithms), we frame this as **LLM-guided specification discovery from a supplied counterexample**. In [`live-ratchet.ts`](./live-ratchet.ts), the LLM loop runs in the outer host script as an external proposer submitting candidates into `Vessel` via `agent.proposeCandidate` (`cap.call("evolve", ...)`); `preBootGate`, `shadowGate`, atomic swap, anti-downgrade lockout, durable session cells, and rollback all execute inside Theseus.

## Recorded Trials (`gpt-6-luna`, `/v1/responses`)

| Trial | Stage & Input Defect | Reasoning | Attempts | Outcome | Key Finding |
|---|---|---|---:|---|---|
| [`ratchet-trial-2026-12-27T03-39-59-389Z.md`](./runs/ratchet-trial-2026-12-27T03-39-59-389Z.md) | **Stage 1 (`P0 -> P1_LLM`)** `[1,1,10], 12 -> [1,1,4]` | `medium` | 2 (89s) | **Committed Gen 3** | Discovered an unexpected **intermediate** spec `P1_LLM`: `Sum(requests) <= budget ==> alloc == requests` (generalizes to `[2,2,10], 14`, permanently locks out `equal-share-v3`, yet leaves scarce-budget waste untouched). Byte-identical spec & TS across both attempts; repaired proof on Attempt 2. |
| [`ratchet-stage2-2026-12-27T03-49-22-838Z.md`](./runs/ratchet-stage2-2026-12-27T03-49-22-838Z.md) | **Stage 2 (`P1_LLM -> P2_LLM`)** `[1,5,10], 15 -> [1,5,5]` | `medium` | 9 (4m16s) | Not admitted | Independently discovered exact Work Conservation (`P2_LLM`), then pivoted to single-pass `fillRec` which regressed Stage 1 on `[10,1,1], 12 -> [4,1,1]` — caught and blocked by Dafny before Worker boot. |
| [`ratchet-stage2-2026-12-27T03-54-41-941Z.md`](./runs/ratchet-stage2-2026-12-27T03-54-41-941Z.md) | **Stage 2 (`P1_LLM -> P2_LLM`)** `[1,5,10], 15 -> [1,5,5]` | `medium` | 8 (6m06s) | Not admitted | Discovered `P2_LLM`, wrote two-phase `equal-share + greedy-fill` passing every pointwise & empirical fairness check yet violating 2-safety monotonicity (`[10,10,10]`, budget `5 -> 6` cuts requester 0 from `3` to `2`) — caught by Dafny before Worker boot. |
| [`ratchet-stage2-2026-12-27T04-10-32-753Z.md`](./runs/ratchet-stage2-2026-12-27T04-10-32-753Z.md) | **Stage 2 (`P1_LLM -> P2_LLM`)** `[1,1,10], 11 -> [1,1,3]` | `high` | 10 (11m11s) | **Committed Gen 12** | Independently formulated exact Work Conservation (`P2_LLM`), invented cursor-advancing round-robin `alloc-cyclic-saturate` + forward-induction monotonicity proof (`48 verified, 0 errors, 0 assumes` in 2.6s), passed **7/7** waste regression checks (2 supplied + 5 unseen), **0 waste** on all 9 live workloads, **4/4** anti-downgrade lockouts (locking out its own Stage-1 code under untouched `preBootGate`), preserved Session 1 history, and allowed host `rollback()` to `P1_LLM` (re-admitting Stage 1's `alloc-saturating`). |

Across the two failed `medium` Stage-2 runs (17 proposals total), independent analysis separated three distinct capabilities:
- **Discovering a missing specification:** 16/17 proposals were formally equivalent in Dafny to exact Work Conservation.
- **Synthesizing a sound implementation:** 15/17 passed all 3 empirical `shadowGate` probes, yet **11 of those 15** failed a 14,500-input behavioral & monotonicity sweep (6/17 passed the full behavioral sweep overall, including 2 that failed fairness) — every buggy proposal was blocked by `preBootGate` before any Worker booted.
- **Constructing machine-checked evidence:** 0/17 in the two `medium` runs; admitted on Attempt 10 of the `high` run (where Attempts 9 and 10 had byte-identical TypeScript and specs, differing by a single additional postcondition line on `Lemma_FirstAvailable`).

### Consequence & Methodological Caveat

- **Emergent anti-cliff guarantee:** Combining immutable Root Resource Monotonicity (`P0`) with the discovered Work Conservation obligation (`P2_LLM`) mathematically implies that every additional unit of budget increases *exactly one* requester's allocation by *exactly one* unit until all demand is satisfied — making budget cliffs like `budget 12 -> 11` dropping total allocation from `12` to `5` universally impossible for all future admitted generations under `P2_LLM`.
- **Controlled-variable caveat:** The winning Stage-2 run changed more than reasoning effort (`medium` → `high`) — it also switched the triggering example from `[1,5,10], 15` to `[1,1,10], 11` (explicitly noting the `12 -> 11` cliff in the prompt) and increased `PCC_MAX_TURNS` from `12` to `15`. Success therefore cannot be attributed to reasoning effort alone.

## Offline Verification (No API Key Required)

Every recorded trial in [`runs/`](./runs/) contains the complete verbatim `specDfy`, `sourceTs`, and `proofDfy` for every attempt. You can independently replay the Stage-1 (`Gen 3`) and Stage-2 (`Gen 12`) winners through the real `preBootGate` (`lsc` + Dafny `--verify-included-files`) offline:

*(Solver note: `npm run verify` and `npm run demo` pass on stock Dafny 4.11's bundled Z3, whereas replaying the verbatim unedited Stage-1 LLM proof below may require Z3 4.14.1 on some Dafny 4.11 installations — pass `DAFNY_SOLVER_PATH=/path/to/z3` if Stage 1 times out.)*

```bash
node -e '
import { readFileSync } from "node:fs";
import { verifyAllocatorCandidate, ROOT_SPEC_DFY } from "./examples/allocator/proof-gate.ts";
const s1 = JSON.parse(readFileSync("./experiments/llm-ratchet/runs/ratchet-trial-2026-12-27T03-39-59-389Z.json", "utf8")).winningAttempt;
const s2 = JSON.parse(readFileSync("./experiments/llm-ratchet/runs/ratchet-stage2-2026-12-27T04-10-32-753Z.json", "utf8")).winningAttempt;
console.log("Stage 1 (P0 -> P1_LLM):", verifyAllocatorCandidate({ prevSpecDfy: ROOT_SPEC_DFY, nextSpecDfy: s1.specDfy, sourceTs: s1.sourceTs, proofDfy: s1.proofDfy }).ok);
console.log("Stage 2 (P1_LLM -> P2_LLM):", verifyAllocatorCandidate({ prevSpecDfy: s1.specDfy, nextSpecDfy: s2.specDfy, sourceTs: s2.sourceTs, proofDfy: s2.proofDfy }).ok);
console.log("Downgrade (P2_LLM -> P1_LLM):", verifyAllocatorCandidate({ prevSpecDfy: s2.specDfy, nextSpecDfy: s1.specDfy, sourceTs: s1.sourceTs, proofDfy: s1.proofDfy }).ok);
'
```

## Re-running Live (Requires `OPENAI_API_KEY` + `OPENAI_MODEL`)

```bash
# Stage 1 (P0 -> P1)
node experiments/llm-ratchet/live-ratchet.ts

# Stage 2 chained from Stage 1's recorded trial (P1 -> P2)
PCC_REASONING_EFFORT=high PCC_MAX_TURNS=15 \
  node experiments/llm-ratchet/live-ratchet.ts \
  --chain-from experiments/llm-ratchet/runs/ratchet-trial-2026-12-27T03-39-59-389Z.json
```
