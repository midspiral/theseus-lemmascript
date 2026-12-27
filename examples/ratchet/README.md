# Proof-Carrying Specification Ratcheting (`P0 -> P1 -> P2`)

An application-level showcase built on **untouched `src/`** demonstrating **monotone specification reflection**: a live system can not only change *how* it satisfies an obligation, it can **ratchet its own specification strictly stronger** while remaining mechanically unable to weaken it via forward `evolve`.

## How It Works (Zero Kernel Changes)

Every generation's immutable `Blueprint` stores its verified specification (`meta.specDfy`) alongside its inline TypeScript implementation (`lang: "ts"`) and Dafny proof (`meta.proofDfy`).

Before spawning any candidate Worker Thread, the application's [`preBootGate`](./ratchet-gate.ts) reads:
- immutable [`root.dfy`](./root.dfy) (`RootObligation`, **`P0`**),
- the currently active generation's verified `meta.specDfy` (`PrevSpec`), and
- the candidate's proposed `meta.specDfy` (`NextSpec`), `source`, and `meta.proofDfy`.

It runs `lsc gen`, `lsc gen-check`, static purity/brace-balance/zero-axiom audits, and `dafny verify --verify-included-files` against immutable [`harness.dfy`](./harness.dfy), checking **two complementary halves**:

1. **Monotone Strengthening (upper bound):**
   - `NextSpec ==> PrevSpec` (cannot weaken the active generation's obligation), and
   - `NextSpec ==> RootObligation` (explicitly anchored to immutable `P0`).
2. **Constructive Realizability (lower bound):**
   - the executable TypeScript function `allocate` satisfies `NextSpec` on **all** valid inputs (ruling out vacuous or contradictory specs such as `false`).

## The Specification Lattice

| Level | Formal Obligation (`preBootGate`) | `greedy` | `equal-share-v3` | `water-fill` |
|---|---|---|---|---|
| **`P0` (Root, immutable)** | Bounded + BudgetCap + Monotonic (2-safety) | Pass | Pass | Pass |
| **`P1` (Ratchet 1)** | `P0` + **Work Conservation** (`Sum(a) == min(b, Sum(r))`) | Pass *(rejected by `shadowGate`: starves)* | **Fail** *(wastes 6 on `[1,1,10], 12`)* | Pass |
| **`P2` (Ratchet 2)** | `P1` + **Max-Min EF1 Fairness** (`a[i] < r[i] ==> a[j] <= a[i] + 1`) | **Fail** | **Fail** | Pass |

Notice the shift from `P1` to `P2`: fairness begins as an empirical `shadowGate` check under `P0`/`P1`, and is then **internalized as a proved universal obligation** in `P2`. Once `P2` commits, forward `evolve` can never downgrade to `P1`, `P0`, drop monotonicity, or substitute vacuous `false`. Only host-initiated `vessel.rollback(...)` can step back to an earlier generation (restoring that generation's code and active spec while preserving Session 1's durable history and immutable Root `P0`).

*(Note: no LLM runs during this deterministic demo; the host seeds candidate repertoires in Session 1 state, and the Worker observes live starvation / budget waste and initiates `cap.call("evolve", ...)` itself. The discrete `water-fill` implementation uses a simple `O(budget * n)` unit-step formulation for transparent Dafny proofs.)*

## Run

```bash
npm run demo:ratchet
npm run test:ratchet
```
