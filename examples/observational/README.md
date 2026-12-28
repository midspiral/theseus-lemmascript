# Observational Reflection: Revising What Is Distinguishable

This example runs on untouched `src/` and reuses [`../noninterference/root.dfy`](../noninterference/root.dfy) and [`../noninterference/gate.ts`](../noninterference/gate.ts) without duplicating them.

In [`examples/noninterference/open_reflection.dfy`](../noninterference/open_reflection.dfy), `P2` (`out == PublicMatches`) was proved both maximal and immune to evolution-channel leaks when the observer sees pure query outputs only (`ObsValueEq`). This example asks what happens under **observational reflection** — when the observation model itself is refined from pure outputs `out` to pairs `(out, cost)` where `cost` is a deterministic step count over bounded stores (`|tags| <= 8`).

---

## 1. Formal Results ([`observational_reflection.dfy`](./observational_reflection.dfy))

Verified in Dafny (**52 verified, 0 errors**, axiom-free), parameterized by an observational equivalence relation `ObsEq` on `CostOutcome(out, cost)` with `ObsValueEq(a, b) := a.out == b.out` and `ObsCostEq(a, b) := a.out == b.out && a.cost == b.cost`:

1. **Coarsening preserves trace NI (`Theorem_CoarseningPreservesTraceNI`):** Trace non-interference under a finer observation model (`ObsCostEq`) implies trace non-interference under any coarser model (`ObsValueEq`).
2. **Parameterized immunity and maximality (`Theorem_ObsRatchetImmunity`, `Theorem_ExactObsMaximality`):** For any `obsEq`, once the monotone ratchet reaches a `SpecImpliesObsNI(anchor, obsEq)` specification, trace non-interference under `obsEq` holds even under untrusted triggers, meta-strategies, and veto gates. Under `ObsCostEq`, any subsequent realizable strengthening is extensionally identical to `anchor`.
3. **Unpadded `P2` violates cost-NI (`Theorem_ValueP2FailsCostNI`):** A linear scan (`cost == |tags|`) satisfies `SpecP2Value` and `ObsValueEq` NI, yet violates per-generation `ObsCostEq` NI (`([10], 1)` vs. `([10], 4)` on low-equivalent stores).
4. **Enriching observations re-opens the evolution channel (`Theorem_EnrichmentReopensEvolutionChannel`):** Even when every policy satisfies value-maximal `SpecP2Value` and is individually `ObsCostEq`-NI (`Pad8` with `cost = 8` and `Pad12` with `cost = 12`), an ungated trigger (`|tags| > 3`) produces identical values (`[[10, 25], [10, 25]]`) while diverging on `ObsCostEq` (`cost = 8` vs. `cost = 12`).
5. **Enrichment breaks `P2` maximality; `P3_FixedCost8` restores immunity and maximality (`Theorem_EnrichmentBreaksMaximalityAndP3RestoresIt`):** `SpecP2Value` is value-maximal under `ObsValueEq`, yet strictly non-maximal under `ObsCostEq` — strictly strengthened by realizable `SpecP3FixedCost8` (`out == PublicMatches && cost == 8`), which restores both `ObsCostEq` ratchet immunity and exact maximality.

---

## 2. Live Worker Reproduction ([`demo.ts`](./demo.ts), [`tests/observational.test.ts`](../../tests/observational.test.ts))

Using [`cost_harness.dfy`](./cost_harness.dfy), observational reflection is expressed directly as a monotone relational strengthening step in `preBootGate`:

| Spec Level | Pointwise Obligation | Relational Obligation | Admissible Candidates |
|---|---|---|---|
| `P2_Value` | `out == PublicMatches && cost >= 0` | `LowEq ==> out1 == out2` | `unpadded`, `pad8-rec`, `pad12-rec`, `pad8-accum` |
| `P2_CostNI` | `out == PublicMatches && cost >= 0` | `LowEq ==> out1 == out2 && cost1 == cost2` | `pad8-rec`, `pad12-rec`, `pad8-accum` (`unpadded` rejected at `preBootGate`) |
| `P3_FixedCost8` | `out == PublicMatches && cost == 8` | `LowEq ==> out1 == out2 && cost1 == cost2` | `pad8-rec`, `pad8-accum` (`pad12-rec` rejected at `preBootGate`) |

On live Node 24 Workers:
1. Under `P2_Value`, `cost-unpadded-p2-val` passes Dafny yet leaks secret count via `cost` (`1` vs. `4`).
2. Tightening to `P2_CostNI` blocks `cost-unpadded-p2-cost` at `preBootGate` (0 Workers booted) and admits both `cost-pad8-rec-p2` and `cost-pad12-rec-p2`.
3. Under `P2_CostNI`, a secret-peeking swap (`tags.length > 3` → `pad12`) keeps outputs identical (`[[10, 25], [10, 25]]`) while leaking via `cost` (`[8, 8]` vs. `[8, 12]`).
4. Tightening byte-identical `cost-pad8-rec` to `P3_FixedCost8` blocks `pad12` at `preBootGate`; the secret-peeking swap moves to structurally distinct `cost-pad8-accum-p3` (tail-recursive accumulator) while keeping `(out, cost)` identical (`[([10, 25], 8), ([10, 25], 8)]`).
5. Host `rollback()` off `P3_FixedCost8` back to `P2_CostNI` restores cost-axis latitude and experimentally re-opens the `[8, 8]` vs. `[8, 12]` leak.

---

## 3. Scope and Cost Model

- **Logical step counter:** `cost` is a self-instrumented logical step count (each recursive scan step and explicit padding step in `padSteps` adds 1) over bounded stores (`|tags| <= 8`), not wall-clock CPU time. Dafny verifies each candidate against this explicit counter.
- **Trusted glue:** the Gen 0 `agent` shell and fixed public `shadowGate` are pinned to Gen 0 by `preBootGate`. The live `P2_CostNI` and `P3_FixedCost8` swap demonstrations intentionally use a secret-peeking swap condition in the driver to test what each specification level permits or prevents.

---

## 4. Run

```bash
npm run test:observational
node examples/observational/demo.ts
```
