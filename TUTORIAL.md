# Theseus Tutorial: Code Walkthrough & Execution Traces

This walkthrough covers the entire codebase in reading order — four source files (`src/`), one formal proof, one contract-linked transition model, and one self-reflective proof-carrying application (`examples/allocator/`).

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
tests/
  core.test.ts         9 core runtime, concurrency & security tests
  kernel_mbt.test.ts   Live Quint MBT conformance (40 traces, 991 steps on real Workers)
  allocator.test.ts    End-to-end 2x2 matrix, security, P0->P1->P2 ratchet, anti-downgrade & rollback
experiments/llm-ratchet/  (optional — not required by `npm run verify` or `npm run demo`)
  README.md            Summary of 4 recorded live LLM specification-discovery trials (P0 -> P1_LLM -> P2_LLM)
  live-ratchet.ts      OpenAI /v1/responses live discovery runner against untouched examples/allocator/ gates
  runs/                4 verbatim recorded trial transcripts (.md + .json)
```

---

## 2. Three Execution Traces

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

---

## 3. Writing Your Own Proof-Carrying Protocol

To attach proof-carrying obligations to a new protocol `proto:my-policy` **without touching `src/`**:

1. Define an immutable host root (`root.dfy`) + ratchet harness (`harness.dfy`) stating your root obligations and direct `NextSpec ==> PrevSpec` / `NextSpec ==> Root` / realizability checks.
2. Supply a `preBootGate` in `new Vessel(bp0, { preBootGate, shadowGate })` that:
   - locates the `proto:my-policy` contributor in `blueprint.contributions`,
   - checks `contrib.exportName` matches the exact function proved in `harness.dfy`,
   - extracts `mod.source` (`lang: "ts"`), `mod.meta?.specDfy`, and `mod.meta?.proofDfy` (reading `PrevSpec` from `vessel.getBlueprint(vessel.getActiveGenId())`),
   - runs `lsc gen`, `lsc gen-check`, axiom/purity/brace-balance audits, and `dafny verify --verify-included-files harness.dfy`.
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
npm run test:allocator  # Consolidated 2x2 matrix, security, P0->P1->P2 ratchet, anti-downgrade & rollback
npm run demo            # Consolidated allocator & specification-ratcheting demo (P0->P1->P2)
npm run verify          # Run all CI checks (excluding TLC)
```

For optional live LLM specification-discovery runs (requiring `OPENAI_API_KEY` and `OPENAI_MODEL`), see [`experiments/llm-ratchet/README.md`](./experiments/llm-ratchet/README.md).
