# Proof-Carrying Non-Interference & Reflective Non-Interference

> *Verifying every program a system may become does not suffice to verify the process of becoming.*

This example runs entirely on **untouched `src/`** (zero edits to the 4-file verified microkernel, Dafny kernel proofs, or Quint/TLC model). Instead of reading 3,300 lines of candidate strings and proof glue, start with the **conceptual reading** below — it explains the entire progression in ~5 minutes, then points to the three short Dafny files that carry the actual mathematics.

---

## Conceptual Reading

### The Setup: A Single Public Observer Over Mixed Public/Secret Records

A data store consists of records tagged as either **public** (`secret = false`) or **secret** (`secret = true`), queried by `(queryTag, minValue)`. Dropping every secret record leaves the store's **`PublicView`**. Two stores are **low-equivalent (`LowEq`)** when they have the exact same `PublicView` — regardless of how many secret records were inserted, deleted, reordered, or edited.

A query policy satisfies **2-safety Non-Interference** when any two low-equivalent stores produce the exact same public answer.

---

### Act 1: Why Single-Run Tests Miss Side Channels — and Why Specs Evolve Along Two Axes

Consider `leak-bounded-scan`, which looks like a harmless performance optimization: scan at most the first 4 records in the store, returning matching public values.

- It **never returns a secret value** (passes every single-run / pointwise check).
- It **passes every empirical probe** in `shadowGate` (all test stores have length ≤ 4).
- Yet on two low-equivalent stores:
  - `[ (tag=1, public, 10) ]` → returns **`[10]`**
  - `[ sec, sec, sec, sec, (tag=1, public, 10) ]` → public record falls past index 4 → returns **`[]`**

A second leak (`leak-secret-lockdown`, returning `[]` whenever a secret shares `queryTag`) fails the same way. Both pass empirical utility probes and their own pointwise proofs, yet Dafny's relational obligation (`RootObligation.Relational`) catches them at `preBootGate` before any Worker boots.

Once confidentiality is anchored at immutable root **`P0`**, the specification ratchet evolves along **two orthogonal axes**:

| Spec | Confidentiality (anchored) | Utility (ratcheting upward) | Allowed Implementations |
|---|---|---|---|
| **`P0`** | Non-Interference | May return `[]` | `deny-all`, `first-match`, `complete` |
| **`P1`** | Non-Interference | Must return a matching public value when one exists | `first-match`, `complete` |
| **`P2`** | Non-Interference | Must return **every** matching public value | `complete` (recursive, accumulator, …) |

Strengthening from `P0 → P1 → P2` progressively forces the system to disclose *more* public information while preserving confidentiality. Host `rollback()` from `P2` back to `P1` re-admits `first-match`, visibly reverting `[10, 25]` back to `[10]`.

---

### Act 2: Why Per-Generation Non-Interference Fails Under Reflection

Now ask the reflective question:

> *If every generation is provably non-interfering, is the evolving system itself non-interfering?*

**No.** Under `P0`, both `deny-all` and `complete` are provably non-interfering. The specification intentionally gives the system **behavioral latitude** — and that exact latitude lets the *choice of which verified program becomes active* encode a secret:

1. **Leak through the reflection trigger (`Theorem_PerGenNI_Insufficient`):** Suppose an innocuous trigger says *"once the store has more than 3 records (`tags.length > 3`), upgrade from `deny-all` to `complete`."* On a 2-step trace, the public-only run stays on `deny-all` (`[[], []]`), while the low-equivalent run with 3 hidden secrets upgrades to `complete` (`[[], [10]]`). Every generation that ever ran was Dafny-verified NI — yet secret count leaked through the generation switch.
2. **Leak through a veto-only admission gate (`Theorem_SecretGate_Insufficient`):** Even when **every policy AND the reflection trigger** are formally verified NI, an admission gate whose *only* authority is to veto/defer upgrades while a secret is present still leaks across steps:

| Step / State | Execution A (no initial secret) | Execution B (transient secret on step 1) |
|---|---|---|
| Initial policy | `deny-all` | `deny-all` |
| Step 1 output | `[]` | `[]` |
| Upgrade to `complete` | **Admitted** | **Vetoed** (deferred) |
| Step 2 input | `[pub: 10]` *(identical)* | `[pub: 10]` *(identical — secret is gone!)* |
| Step 2 output | **`[10]`** | **`[]`** |
| Final active policy | `complete` | `complete` |

Both runs start on `deny-all`, end on `complete`, and receive identical input on step 2 after the secret has disappeared — yet the system remembers the transient secret through *when* evolution was vetoed. **The installed code is itself information-bearing state.**

#### The Compositional Discipline (`Theorem_ReflectiveTraceNonInterference`)

To preserve trace-level Non-Interference across self-modification, three obligations must hold together:
1. **Computation NI:** every admitted `proto:query-policy` module satisfies 2-safety NI.
2. **Reflection Trigger NI:** the `proto:reflection-policy` module (`decideNextPolicy`) itself satisfies 2-safety NI.
3. **Low-Observable Admission:** the admission gate (`preBootGate` + `shadowGate`) depends only on public/static evidence, never on live secrets.

Neither (2) nor (3) can be dropped in general (shown by the two counterexamples above).

---

### Act 3: Open-Ended Reflection, the Meta-Trigger Leak, and Ratchet Immunity

Act 2 assumed a fixed policy catalog, fixed trigger, and fixed gate. What happens when the system can **synthesize arbitrary new implementations**, **rewrite its own reflection strategy**, and **strengthen its own specifications**?

1. **Open-ended composition (`Theorem_OpenReflectiveTraceNI`):** Replacing finite policy indices with arbitrary open-ended functions `(policy, spec, strategy)` compared by **extensional equivalence** yields an inductive trace-NI theorem with no fixed catalog — provided the meta-level rule that updates the reflection strategy is *also* non-interfering.
2. **The reflection tower is real (`Theorem_MetaTriggerLeak`):** If you verify every policy (`PolicyNI`) **and** every first-order trigger (`StrategyNI`), a secret-dependent meta-decision choosing *which verified trigger to install* (`upgrade-to-first` vs `upgrade-to-complete`) still leaks on step 3 (`[[], [], [10]]` vs `[[], [], [10, 25]]`).
3. **The escape hatch — Ratchet Immunity (`Theorem_RatchetClosesEvolutionChannel`):** The evolution channel only exists because of **specification latitude** (multiple non-equivalent programs satisfying the active spec). Once monotone ratcheting reaches a **deterministic NI specification** — proved for `P2: out == PublicMatches` (`Theorem_P2RatchetImmune`) — latitude drops to **zero**:
   - Every future admitted implementation is extensionally identical on all valid inputs.
   - Therefore, **even an untrusted, secret-peeking trigger, meta-strategy, open-ended synthesizer, and secret-peeking veto gate can no longer leak secrets through modeled public outputs.**
   - Crucially, the system is **not frozen**: under `P2`, our live Worker demo swaps structurally distinct implementations (`policy-complete-p2` recursive cons ↔ `policy-complete-accum-p2` tail-recursive accumulator) on secret-bearing traces with zero output divergence.
   - **Rollback re-opens the channel (`Theorem_P1HasLatitude`):** When the host calls `rollback()` from `P2` back to `P1`, behavioral latitude returns — and the *exact same* secret-peeking trigger immediately leaks again (`[[10, 25], [10, 25]]` vs `[[10, 25], [10]]`).

```
  P0 (high latitude)  ──ratchet──▶  P1 (partial latitude)  ──ratchet──▶  P2 (zero latitude)
  [evolution leaks                  [evolution leaks                      [evolution channel CLOSED
   unless trigger &                  unless trigger &                      on pure outputs even under
   gate are NI]                      gate are NI]                          untrusted triggers & gates;
                                            ▲                              live code swaps still work]
                                            └────── host rollback() ───────┘
                                              (restores latitude → re-opens channel)
```

---

## Reading the Code (10-Minute Fast Path)

Most of the line count in this folder is inline TypeScript candidate strings and repetitive induction proofs. To audit the actual formal claims quickly, read **only these three Dafny files first**:

1. [`root.dfy`](./root.dfy) *(82 lines)* — `PublicTags`, `PublicValues`, `LowEq`, and root 2-safety Non-Interference.
2. [`reflective_composition.dfy`](./reflective_composition.dfy) *(344 lines, 34 VCs)* — Act 2's sufficiency theorem and trigger / veto-gate counterexamples.
3. [`open_reflection.dfy`](./open_reflection.dfy) *(685 lines, 65 VCs)* — Act 3's open-ended composition (`Theorem_OpenReflectiveTraceNI`), second-order meta-trigger leak (`Theorem_MetaTriggerLeak`), and Ratchet Immunity (`Theorem_RatchetClosesEvolutionChannel`, `Theorem_P2RatchetImmune`, `Theorem_P1HasLatitude`).

### Complete File Map

| Layer | Files | Role |
|---|---|---|
| **Act 1 (Per-Gen NI + Ratchet)** | [`root.dfy`](./root.dfy), [`harness.dfy`](./harness.dfy), [`gate.ts`](./gate.ts), [`candidates.ts`](./candidates.ts), [`demo.ts`](./demo.ts) | Immutable `P0` root & direct `{}` ratchet harness, `preBootGate` + `shadowGate`, side-channel leaks, byte-identical `P1 → P2` `complete`, and live demo. |
| **Act 2 (Reflective NI)** | [`reflective_composition.dfy`](./reflective_composition.dfy), [`trigger_harness.dfy`](./trigger_harness.dfy), [`triggers.ts`](./triggers.ts), [`reflective.ts`](./reflective.ts) | Fixed-catalog composition proof + dual-protocol `preBootGate` (`proto:query-policy` + `proto:reflection-policy`) + live Worker reproductions. |
| **Act 3 (Open-Ended & Immunity)** | [`open_reflection.dfy`](./open_reflection.dfy), [`open_reflection.ts`](./open_reflection.ts) | Open-ended composition + Ratchet Immunity proof, tail-recursive `COMPLETE_ACCUM_P2`, live meta-trigger leak, `P2` code-swap immunity & rollback re-opening. |
| **Tests** | [`tests/noninterference.test.ts`](../../tests/noninterference.test.ts), [`tests/reflective_noninterference.test.ts`](../../tests/reflective_noninterference.test.ts), [`tests/open_reflection.test.ts`](../../tests/open_reflection.test.ts) | Dafny verification + live Node 24 Worker end-to-end tests for all three acts. |

---

## Scope & Trust Boundary

- **What Dafny verifies:** The abstract trace theorems (`reflective_composition.dfy`, `open_reflection.dfy`), every candidate `query` module (`harness.dfy`), and every candidate `decideNextPolicy` trigger (`trigger_harness.dfy`) — all checked with 0 assumes and 0 axioms.
- **Trusted glue:** The thin Gen 0 `agent` shell wiring the two protocols to `cap.call("evolve", ...)` and the fixed public `shadowGate` are pinned to Gen 0 by `preBootGate` and audited as trusted host glue (not lowered through LemmaScript).
- **Out-of-scope channels:** Ratchet Immunity applies to the modeled **pure query outputs**; distinct extensionally equivalent implementations under `P2` (e.g., recursive vs. accumulator) can still differ in wall-clock timing, memory allocation, or stack depth.

---

## Run

```bash
npm run test:noninterference   # Act 1: 2-safety NI, side-channel leaks, P0 -> P1 -> P2 ratchet & rollback
npm run test:reflective-ni     # Act 2: reflective_composition.dfy (34 VCs) + dual-protocol live Worker tests
npm run test:open-reflection   # Act 3: open_reflection.dfy (65 VCs) + meta-trigger leak + P2 Ratchet Immunity

node examples/noninterference/demo.ts
node examples/noninterference/reflective.ts
node examples/noninterference/open_reflection.ts
```
