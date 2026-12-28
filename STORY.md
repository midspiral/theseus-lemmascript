# The Story of Theseus

Theseus explores a single question: **how can a running program modify itself without silently breaking the rules you care about?**

The repository is organized as a small verified microkernel (`src/`, 4 files) plus three examples that climb one conceptual staircase — from changing code, to changing specifications, to changing what counts as observable.

---

## The Microkernel (`src/`)

Theseus runs live code inside a Node.js Worker Thread and lets that code propose replacements for itself. The host stays in control through five rules (verified in Dafny and Quint/TLC):

1. **Protocols** name the extension points that are allowed to change.
2. **Generations** give each version an immutable snapshot.
3. **Two admission gates** govern every swap:
   - `preBootGate` checks static or formal evidence *before* any new Worker boots.
   - `shadowGate` runs empirical checks inside an isolated shadow Worker without touching live state.
4. **Capabilities** never escalate across replacements.
5. **Pinning and rollback** keep in-flight requests safe while letting the host revert to an earlier generation — all the way back to Generation 0.

The microkernel itself knows nothing about Dafny, proofs, allocators, or security policies. It enforces *when* evidence must be checked and *how* swaps commit or revert; each application decides *what* counts as evidence.

---

## Step 1: Changing Code, Then Tightening the Rules (`examples/allocator/`)

The first example puts a resource allocator behind `preBootGate` (LemmaScript + Dafny) and `shadowGate` (empirical fairness probes).

- **Implementation reflection:** Generation 0 is a greedy allocator satisfying basic safety (`P0`: never exceed the budget, and giving more budget never hurts any requester). On `[10, 10, 10]` with budget `12`, it starves the third requester (`[10, 2, 0]`). Swapping in a better implementation exposes why both gates matter:
  - An all-zeros allocator passes formal safety (`P0`), but fails empirical fairness (`shadowGate`).
  - A sneaky hybrid allocator passes *every* empirical fairness probe, yet silently violates monotonicity (`[5, 0, 0] → [2, 2, 2]` when budget rises from `5` to `6`), so Dafny rejects it at `preBootGate` before a Worker ever boots.
  - A verified equal-share allocator passes both gates — yet on `[1, 1, 10]` with budget `12`, it wastes 6 units (`[1, 1, 4]`) while still satisfying `P0`.

- **Specification reflection (the ratchet):** To prevent future replacements from re-introducing waste or starvation, the running system can **strengthen its own specification** (`P0 → P1: work-conserving → P2: max-min fair`). Each proposed replacement must prove that the new specification implies the currently active one (`NextSpec ==> PrevSpec`) and is realizable by the proposed code.
  - Between `P1` and `P2`, the TypeScript code and Dafny proof are **byte-for-byte identical** — only the standard imposed on future replacements changes.
  - Once `P2` is active, the system cannot weaken its own rules back to `P1`; only the host operator calling `rollback()` can relax them.

In optional live trials ([`experiments/llm-ratchet/`](./experiments/llm-ratchet/README.md)), an LLM given the waste counterexample discovered an unexpected intermediate rule (`P1_LLM`), then exact work conservation (`P2_LLM`), while `preBootGate` blocked 11 of 15 empirical-probe-passing attempts that broke monotonicity on unseen inputs.

---

## Step 2: Does Verifying Every Version Verify *Switching* Between Versions? (`examples/noninterference/`)

The second example moves to confidentiality: a data store mixes **public** and **secret** records, and changing secret records must never change what a public observer sees (**2-safety non-interference**).

1. **Per-generation non-interference:** A bounded scan (inspecting at most 4 records) never returns a secret value and passes every empirical probe, yet prepending 4 secret records pushes a public record out of window (`[10] → []`). Dafny catches it at `preBootGate`. Utility then ratchets `P0 → P1 → P2` while confidentiality stays anchored at `P0`.
2. **The evolution side channel:** Suppose Generation 0 (`deny-all`) is proved non-interfering, and Generation 1 (`complete`, returning all matching public records) is *also* proved non-interfering. **Switching from Generation 0 to Generation 1 can still leak secrets:**
   - If a reflection trigger upgrades once the store has more than 3 records, an attacker sees `[]` vs. `[10]` on the next query and learns there were hidden secrets.
   - Even if *both* the policies and the trigger are proved non-interfering, a **veto-only admission gate** that defers upgrades while a secret is present still leaks: two runs start on `deny-all`, end on `complete`, and receive literally the same input on step 2 after the secret is gone — yet return `[10]` vs. `[]` because one upgraded earlier than the other.
   - Even if every policy and every first-order trigger is proved non-interfering, a secret-dependent meta-decision choosing *which verified trigger* to install still leaks on step 3.

   The lesson: *verifying every program a system may become does not suffice to verify the process of becoming.* To preserve trace-level non-interference across self-modification, the computation, the reflection trigger, and the admission gate must all respect low-equivalence.

3. **Wiggle room (latitude) and specification maximality:** Why did switching leak in the first place? Because underspecified contracts (`P0`, `P1`) intentionally allow multiple distinct answers (`[]`, `[10]`, `[10, 25]`). That wiggle room is what lets a reflective system adapt — and it is the exact same wiggle room that lets *which version runs* carry a secret.
   - Once the ratchet reaches `P2` (*return every matching public record*), wiggle room drops to zero: only one output is legal for any input.
   - At `P2`, **every subsequent realizable strengthening is extensionally identical to `P2`** (specification evolution has reached its limit), and output-level evolution leaks disappear even under untrusted triggers or veto gates — while the system can still hot-swap structurally different implementations underneath (recursive vs. tail-recursive accumulator).
   - Host `rollback()` from `P2` back to `P1` restores wiggle room and immediately re-opens the leak.

---

## Step 3: Maximality Depends on What the Observer Can See (`examples/observational/`)

Is `P2` truly the end of the road? **Only if the observer sees pure return values.**

Suppose the observer can also see a logical step count `cost` alongside the output list `out` (over bounded stores of at most 8 records):

| Specification | What Remains Malleable (Within the Modeled Observations) |
|---|---|
| `P2_Value` | Implementation and logical cost |
| `P2_CostNI` | Implementation and choice of individually cost-NI cost |
| `P3_FixedCost8` | Implementation alone (`pad8-rec` ↔ `pad8-accum`) |

1. A linear scan satisfying value-maximal `P2` leaks secret count through `cost` (`1` step vs. `4` steps).
2. Strengthening the relational obligation to `P2_CostNI` blocks the unpadded scan and admits padded versions (e.g., padded to 8 steps or 12 steps). Both are individually cost-non-interfering — yet choosing between 8-step and 12-step based on secrets leaks again (`[8, 8]` vs. `[8, 12]`, even while returned lists stay `[10, 25]`).
3. Because widening the observation relation creates fresh wiggle room along the `cost` axis, `P2` is no longer maximal. Ratcheting one rung higher to `P3_FixedCost8` (*return all matching public records AND take exactly 8 steps*) restores both immunity and maximality modulo `(out, cost)` — while still allowing live swaps between structurally distinct 8-step algorithms. Rolling back to `P2_CostNI` re-opens the cost leak.

---

## The Thread Running Through All Three

1. **Malleability comes from specification latitude** — the gap between what the rules forbid and what they pin down.
2. **Reflection turns latitude into state** — the choice of *which* verified version runs (or *when* an upgrade is admitted) can carry information across steps unless triggers and gates obey the same discipline.
3. **Monotone ratcheting trades latitude for immunity** — tightening the rules eventually leaves only implementation freedom, until a richer observation model reveals new distinctions and starts the cycle one level up.

For the file map, verification commands, and Trusted Computing Base, see [`README.md`](./README.md). For step-by-step runtime traces, see [`TUTORIAL.md`](./TUTORIAL.md).
