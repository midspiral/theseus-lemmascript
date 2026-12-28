# Observational Maximality and Cost-Aware Ratcheting

This example runs on untouched `src/` and reuses [`../noninterference/root.dfy`](../noninterference/root.dfy) and [`../noninterference/gate.ts`](../noninterference/gate.ts) (including `verifySpecRatchetCandidate`).

In [`examples/noninterference/open_reflection.dfy`](../noninterference/open_reflection.dfy), `P2` (`out == PublicMatches`) was proved maximal and immune to evolution-channel leaks when the observer sees pure query outputs only (`ObsValueEq`). This example shows that **maximality is relative to what the observer can distinguish**: comparing the same executions under a finer observation relation `ObsCostEq` (which observes `(out, cost)` over bounded stores `|tags| <= 8`), `P2` loses both immunity and maximality until the specification ratchets along the cost axis.

| Specification | What Remains Malleable (Within the Modeled Observations) |
|---|---|
| `P2_Value` | Implementation and logical cost |
| `P2_CostNI` | Implementation and choice of individually cost-NI cost |
| `P3_FixedCost8` | Implementation alone (`pad8-rec` ↔ `pad8-accum`) |

*Framing note:* The formal model compares identical executions under two fixed observation relations (`ObsValueEq` vs. `ObsCostEq`), while the live system strengthens its relational obligations from `P2_Value` to `P2_CostNI` and `P3_FixedCost8`. The observer itself does not dynamically change mid-execution.

---

## 1. Formal Results ([`observational_reflection.dfy`](./observational_reflection.dfy))

Verified in Dafny (**52 verified, 0 errors**, axiom-free), parameterized by an observational equivalence relation `ObsEq` on `CostOutcome(out, cost)`:

1. **Coarsening preserves trace NI (`Theorem_CoarseningPreservesTraceNI`):** Trace non-interference under a finer relation (`ObsCostEq`) implies trace non-interference under any coarser relation (`ObsValueEq`).
2. **Unified observational immunity and maximality (`Theorem_ObsRatchetImmunity`, `Theorem_ObsMaximality`):** For any `obsEq`, once the monotone ratchet reaches a `SpecImpliesObsNI(anchor, obsEq)` specification, trace non-interference under `obsEq` holds even under untrusted triggers, meta-strategies, and veto gates. For any transitive `obsEq`, every realizable strengthening of `anchor` preserves the set of observable outcomes modulo `obsEq` (`SpecObsEq`).
3. **Unpadded `P2` violates cost-NI (`Theorem_ValueP2FailsCostNI`):** A linear scan (`cost == |tags|`) satisfies `SpecP2Value` and `ObsValueEq` NI, yet violates per-generation `ObsCostEq` NI (`([10], 1)` vs. `([10], 4)` on low-equivalent stores).
4. **Enrichment re-opens the evolution channel (`Theorem_EnrichmentReopensEvolutionChannel`):** With a fixed strategy (`meta` always returns `KeepStrategy`) whose proposals all satisfy value-maximal `SpecP2Value` and are individually `ObsCostEq`-NI (`Pad8` and `Pad12`), an ungated trigger (`|tags| > 3`) yields identical values (`[[10, 25], [10, 25]]`) while diverging on `ObsCostEq` (`cost = 8` vs. `cost = 12`).
5. **Enrichment breaks `P2` maximality; `P3_FixedCost8` restores both (`Theorem_EnrichmentBreaksMaximalityAndP3RestoresIt`):** Both `SpecP2Value` (under `ObsValueEq`) and `SpecP3FixedCost8` (under `ObsCostEq`) follow as instances of `Theorem_ObsMaximality`; under `ObsCostEq`, `SpecP2Value` is strictly non-maximal and strictly strengthened by realizable `SpecP3FixedCost8`.

---

## 2. Live Worker Reproduction ([`demo.ts`](./demo.ts), [`tests/observational.test.ts`](../../tests/observational.test.ts))

Using [`cost_harness.dfy`](./cost_harness.dfy), both the demo and tests share `runObservationalScenario`:

1. Under `P2_Value`, `cost-unpadded-p2-val` passes Dafny yet leaks secret count via `cost` (`1` vs. `4`).
2. Strengthening the relational obligation to `P2_CostNI` blocks `cost-unpadded-p2-cost` at `preBootGate` (0 Workers booted) and blocks downgrading back to `P2_Value`.
3. Under `P2_CostNI`, swapping two individually cost-NI policies (`pad8` → `pad12` when `tags.length > 3`) preserves pure outputs (`[[10, 25], [10, 25]]`) while leaking via `cost` (`[8, 8]` vs. `[8, 12]`).
4. Tightening byte-identical `cost-pad8-rec` to `P3_FixedCost8` blocks `pad12` at `preBootGate`; the secret-peeking swap moves to structurally distinct `cost-pad8-accum-p3` (tail-recursive accumulator) while keeping `(out, cost)` identical (`[([10, 25], 8), ([10, 25], 8)]`).
5. Host `rollback()` off `P3_FixedCost8` back to `P2_CostNI` restores cost-axis latitude and experimentally re-opens the `[8, 8]` vs. `[8, 12]` leak.

---

## 3. Scope and Cost Model

- **Self-instrumented logical counter:** `cost` is an explicit logical step counter returned by each candidate over bounded stores (`|tags| <= 8`, enforced at runtime in `runCostQuery`). Dafny verifies properties of that counter; its correspondence to actual computational work (and wall-clock timing) remains trusted.
- **Trusted glue:** the Gen 0 `agent` shell (including input domain validation) and fixed public `shadowGate` are pinned to Gen 0 by `preBootGate`. The `P2_CostNI` and `P3_FixedCost8` swap demonstrations intentionally use a secret-peeking swap condition in the driver to show what each specification level permits or prevents.

---

## 4. Run

```bash
npm run test:observational
node examples/observational/demo.ts
```
