# Theseus Tutorial: Code Walkthrough & Execution Traces

This walkthrough covers the entire codebase in reading order — four source files (`src/`), one formal kernel proof, one contract-linked transition model, and the proof-carrying examples (`examples/allocator/`, `examples/noninterference/`, and `examples/observational/`).

---

## 1. Code Map

```
src/
  kernel.ts            Pure verified guards (open protocols, caps, swap, Read-Copy-Update (RCU), effects)
  kernel.contracts.qnt Auto-generated Quint contracts (`lemmascript-quint check src/kernel.ts`)
  types.ts             Blueprint, ModuleBundle (lang:"js"|"ts", opaque meta), VesselOptions
  worker.mjs           Node 24 Worker Thread loader + cap.call bridge
  vessel.ts            Host control plane, durable cells, Worker pool, capability membrane
proofs/src/
  kernel.dfy           Unbounded Dafny proof of src/kernel.ts (68 verified, 0 errors, 0 assumes)
specs/
  kernel.qnt           Contract-linked transition model (7 global safety invariants)
  bug_*.qnt            3 negative controls (aborted commit, skipped pre-boot, broken RCU)
examples/allocator/
  root.dfy             Immutable root obligations P0 (Boundedness, BudgetCap, Monotonicity)
  harness.dfy          Immutable ratchet harness (NextSpec ==> PrevSpec, NextSpec ==> Root, realizability)
  proof-gate.ts        Application preBootGate (LemmaScript + Dafny) & shadowGate (fairness)
  candidates.ts        Specs (P0/P1/P2), 2x2 controls, equal-share-v3, and byte-identical P1/P2 water-fill
  demo.ts              Deterministic demo: P0 code evolution, P0->P1->P2 spec ratcheting, anti-downgrade & rollback
examples/noninterference/
  root.dfy             Immutable 2-safety Non-Interference root (PublicTags/PublicValues/LowEq)
  harness.dfy          Immutable ratchet harness for proto:query-policy (P0 -> P1 -> P2)
  trigger_harness.dfy  Immutable Trigger NI harness for proto:reflection-policy (decideNextPolicy)
  reflective_composition.dfy  Dafny proof (34 VCs): Trace NI composition + trigger & veto-gate counterexamples
  open_reflection.dfy  Dafny proof (69 VCs): open-ended composition, meta-trigger leak & P2 maximality/immunity
  gate.ts / candidates.ts / triggers.ts / demo.ts / reflective.ts / open_reflection.ts
examples/observational/
  observational_reflection.dfy  Dafny proof (52 VCs): unified ObsEq maximality, cost-channel enrichment & P3 immunity
  cost_harness.dfy     Immutable ratchet harness for proto:cost-query-policy (P2_Value -> P2_CostNI -> P3_FixedCost8)
  demo.ts              Cost-instrumented candidates, runtime domain guard, and paired scenario runner
tests/
  core.test.ts         9 core runtime, concurrency & security tests
  kernel_mbt.test.ts   Live Quint MBT conformance (40 traces, 991 steps on real Workers)
  allocator.test.ts    End-to-end 2x2 matrix, security, P0->P1->P2 ratchet, anti-downgrade & rollback
  noninterference.test.ts / reflective_noninterference.test.ts / open_reflection.test.ts / observational.test.ts
experiments/llm-ratchet/  (optional — not required by `npm run verify` or `npm run demo`)
  README.md            Summary of 4 recorded live LLM specification-discovery trials (P0 -> P1_LLM -> P2_LLM)
  live-ratchet.ts      OpenAI /v1/responses live discovery runner against untouched examples/allocator/ gates
  runs/                4 verbatim recorded trial transcripts (.md + .json)
```

---

## 2. Four Execution Traces

### Trace A — Implementation & Specification Reflection (`examples/allocator/demo.ts`)

1. Host boots `Vessel` with `GEN0_GREEDY` under `P0:root` and two host gates (`preBootGate`, `shadowGate`).
   - Inside `Vessel.boot()` ([`src/vessel.ts`](./src/vessel.ts)), `preBootGate` verifies Gen 0's inline TypeScript + `meta.proofDfy` against immutable `root.dfy` and `harness.dfy` **before** spawning Gen 0's Worker. Only once `spawnWorker(0)` reports `ready` does `gen0.committed` flip to `true`.
2. **Implementation reflection under fixed `P0`:** Host sends `[10, 10, 10], budget = 12` to `agent.runAndReflect`. Gen 0 returns `[10, 2, 0]` (starvation), logs to durable `history`, and initiates `cap.call("evolve", ...)` across a pre-seeded repertoire:
   - `alloc-zeros`: passes `preBootGate` (`P0`), fails `shadowGate` (`rejected_shadow`).
   - `alloc-hybrid-nonmono`: fails `preBootGate` (monotonicity refuted by Dafny), **zero shadow Worker booted**.
   - `alloc-smuggler` / `alloc-broken-helper`: rejected at `preBootGate`.
   - `alloc-equal-share-v3`: passes both gates and commits live under `P0`.
3. **Specification reflection (`P0 -> P1 -> P2`):** On `[1, 1, 10], budget = 12`, `equal-share-v3` returns `[1, 1, 4]` (wasting 6 units despite satisfying `P0`). The Worker initiates Ratchet 1 (`P0 -> P1:work-conserving`): `equal-share-v3` fails `preBootGate`, `greedy` passes `preBootGate` but fails `shadowGate`, and `water-fill` commits. Next, submitting **byte-identical `water-fill` TS & proof** under `P2:work-conserving+maxmin-ef1` tightens the active spec with zero code change.
4. **Anti-downgrade vs. host rollback:** While `P2` is active, resubmitting identical `water-fill` under `P1` (or `equal-share-v3` under `P0`, or vacuous `false`, or brace-escape) is rejected at `preBootGate` before any Worker boots. Host `vessel.rollback()` steps back to `P1` (making `water-fill` under `P1` accepted again), and rolling back again restores unbrickable Gen 0 (`P0`) while preserving durable Session 1 history.

### Trace B — Two-Gate Admission Inside `Vessel.evolve()` (`src/vessel.ts`)

1. **Origin & freshness checks:** verifies `!isShutDown`, originating invocation is still live/authorized (`isAuthorizedLive`), and `baseGenId === activeGenId` (also verifying `baseGenId === originInv.genId` when called from a Worker invocation).
2. **Immutable snapshot:** clones `params.blueprint` once into `stagedBp`. Mutating the caller's blueprint afterwards cannot affect either verification or Worker boot.
3. **Kernel static admission:** checks Dafny-verified `capsSafe` (monotone caps, no `cap:root`), `generationValid` (unique IDs, valid references, `"unique"` cardinality `<= 1`), and `canStage`.
4. **Gate 1 (`preBootGate`):** runs asynchronously with `AbortSignal.any([params.abortSignal, shutdownCtrl.signal])` on a clone of `stagedBp`. On rejection, throw, or abort, `cleanup()` resets `swap` to `idle` without ever spawning a Worker.
5. **Shadow boot + Gate 2 (`shadowGate`):** checks verified `canBeginShadow` (which requires `preBootPassed === true`), boots shadow Worker from `stagedBp` (stripping erasable TS via `stripTypeScriptTypes` when `lang === "ts"`), clones live cells into `shadowCells`, runs `shadowGate`, then fences all shadow invocations before commit.
6. **Atomic commit:** re-verifies origin authorization via `canCommit`, promotes Worker (`shadow = false`), sets `rollbackGenId = oldActive`, flips `activeGenId = candId`, deletes `shadowCells`, and reclaims drained generations (`reclaimEligible`).

### Trace C — RCU Pinning, Split-Phase Reclamation & Unbrickable Rollback

1. Session 1 starts a long step pinned to Gen 0 (`steps` contains `{ stepId: 1, sessionId: 1, genId: 0 }`). Any overlapping `runStep(1, ...)` is rejected by `canStartStep` (`countSessionSteps === 0`).
2. While Session 1 is still running on Gen 0, Gen 1 and Gen 2 commit cleanly (`activeGenId = 2`, `rollbackGenId = 1`).
3. `canBeginReclaim` refuses to reclaim Gen 0 (permanent keel), Gen 2 (active), Gen 1 (rollback anchor), or any generation referenced by `steps`.
4. When a third generation commits (`active = 3, rollback = 2`), Gen 1 becomes eligible: `reclaimGeneration(1)` sets `reclaiming = true` **synchronously** before `await terminateWorker(1)`, then marks `terminated = true`.
5. Rolling back from Gen 3 → Gen 2 computes `nextRollbackAnchor(gen2, parentUsable = false) = 0`, automatically falling back to the unbrickable Gen 0 anchor instead of a reclaiming/terminated Gen 1.

### Trace D — Reflective Non-Interference, Evolution Side Channels & Ratchet Immunity (`examples/noninterference/`)

1. **Per-generation 2-safety NI (`demo.ts`):** `leak-bounded-scan` (inspects at most 4 records) passes every empirical utility probe and its own pointwise proof, yet fails `RootObligation.Relational` at `preBootGate` before any Worker boots because prepending 4 secrets pushes a public match out of window (`[10]` → `[]`). Utility ratchets `P0 -> P1 -> P2` while confidentiality stays anchored to `P0`; host `rollback()` to `P1` re-admits `first-match` (`[10, 25]` → `[10]`).
2. **Evolution side channels (`reflective.ts`):** Even when every query policy (`deny-all`, `complete`) is formally verified NI, an ungated length trigger (`tags.length > 3`) leaks secret count through *whether* the system upgrades (`[[], []]` vs `[[], [10]]`). Gating **both** `proto:query-policy` and `proto:reflection-policy` (`trigger_harness.dfy`) rejects leaking triggers with 0 Workers booted and keeps public outputs (`[[], [10], [10, 25]]`) and policy-index trajectories (`[0, 1, 2, 2]`) identical across low-equivalent traces — unless a secret-peeking `shadowGate` vetoes evolution (`Theorem_SecretGate_Insufficient`).
3. **Meta-trigger leak vs. Ratchet Immunity (`open_reflection.ts`):** Even when every query policy *and* every first-order trigger (`trigger-ni-to-first`, `trigger-ni-to-complete`) passes Dafny NI, a secret-dependent meta-decision choosing which verified trigger to install leaks on step 3 (`[[], [], [10]]` vs `[[], [], [10, 25]]`). Once the ratchet reaches deterministic `P2` (`out == PublicMatches`), behavioral latitude drops to zero: an ungated secret-peeking trigger swaps live TypeScript implementations (`policy-complete-p2` → `policy-complete-accum-p2`) on the secret trace with zero output divergence (`[[10, 25], [10, 25]]`). Host `rollback()` back to `P1` restores latitude and immediately re-opens the leak (`[[10, 25], [10, 25]]` vs `[[10, 25], [10]]`).
4. **Observational maximality (`examples/observational/demo.ts`):** When logical step count `cost` becomes observable (`ObsCostEq`, bounded stores `<= 8`), unpadded `P2` leaks secret count (`cost 1` vs `4`) and is blocked once the relational obligation strengthens to `P2_CostNI`. Under `P2_CostNI`, swapping two individually cost-NI padded policies (`cost 8` vs `12`) still leaks via `cost` (`[8, 8]` vs `[8, 12]`). Tightening to `P3_FixedCost8` blocks `pad12`, allows live swaps between distinct 8-step implementations (`cost-pad8-rec-p3` ↔ `cost-pad8-accum-p3`) with identical `(out, cost)` observations, and host `rollback()` back to `P2_CostNI` re-opens the cost leak.

---

## 3. Writing Your Own Proof-Carrying Protocol

To attach proof-carrying obligations to a new protocol `proto:my-policy` **without touching `src/`**:

1. Define an immutable host root (`root.dfy`) + ratchet harness (`harness.dfy`) stating your root obligations and direct `NextSpec ==> PrevSpec` / `NextSpec ==> Root` / realizability checks.
2. Supply a `preBootGate` in `new Vessel(bp0, { preBootGate, shadowGate })` that:
   - locates the `proto:my-policy` contributor in `blueprint.contributions`,
   - checks `contrib.exportName` matches the exact function proved in `harness.dfy`,
   - extracts `mod.source` (`lang: "ts"`), `mod.meta?.specDfy`, and `mod.meta?.proofDfy` (reading `PrevSpec` from `vessel.getBlueprint(vessel.getActiveGenId())`),
   - runs `lsc gen`, `lsc gen-check`, axiom/purity/brace-balance audits, `dafny verify --verify-included-files harness.dfy`, and `dafny audit` over every file (it skips included ones).
3. Supply a `shadowGate` for empirical / performance / utility checks that live outside formal soundness.

---

## 4. Verification Commands

```bash
npm run typecheck       # TypeScript strict typecheck across src/, examples/, tests/, experiments/llm-ratchet/
npm run verify:dafny    # lsc gen-check + axiom check + dafny verify proofs/src/kernel.dfy
npm run verify:quint    # lemmascript-quint check + Quint sim + 3 negative controls
npm run verify:tlc      # Exhaustive TLC (20.5M states) + 3 TLC negative controls
npm run test:mbt        # Live Quint MBT conformance against real Node 24 Workers (40 traces)
npm run test:core       # 9 core runtime, TOCTOU, shutdown, concurrent-boot, aborted-commit & security tests
npm run test:allocator       # Consolidated 2x2 matrix, security, P0->P1->P2 ratchet, anti-downgrade & rollback
npm run test:noninterference # 2-safety Non-Interference, side-channel leaks, P0->P1->P2 ratchet & rollback
npm run test:reflective-ni   # reflective_composition.dfy (34 VCs) + dual-protocol live Worker tests
npm run test:open-reflection # open_reflection.dfy (69 VCs) + meta-trigger leak, P2 swap immunity & rollback
npm run test:observational   # observational_reflection.dfy (52 VCs) + cost leak, P3_FixedCost8 immunity & rollback
npm run demo                 # Consolidated allocator & specification-ratcheting demo (P0->P1->P2)
npm run verify               # Run all CI checks (excluding TLC)
```

For optional live LLM specification-discovery runs (requiring `OPENAI_API_KEY` and `OPENAI_MODEL`), see [`experiments/llm-ratchet/README.md`](./experiments/llm-ratchet/README.md).
