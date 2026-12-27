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
  obligation.dfy       Immutable host obligations (Boundedness, BudgetCap, Monotonicity)
  proof-gate.ts        Application preBootGate (LemmaScript + Dafny) & shadowGate (fairness)
  candidates.ts        Gen 0 greedy, 2x2 controls, and verbatim LLM equal-share-v3
  demo.ts              Deterministic demo: Worker detects starvation and initiates cap.call("evolve") from a candidate repertoire
tests/
  core.test.ts         9 core runtime, concurrency & security tests
  kernel_mbt.test.ts   Live Quint MBT conformance (40 traces, 991 steps on real Workers)
  allocator.test.ts    End-to-end proof-carrying allocator 2x2 matrix, export-binding & shell-pinning checks
```

---

## 2. Three Execution Traces

### Trace A — Self-Reflective Evolution (`runAndReflect` in `examples/allocator/demo.ts`)

1. Host boots `Vessel` with `GEN0_GREEDY` and two host gates (`preBootGate`, `shadowGate`).
   - Inside `Vessel.boot()` ([`src/vessel.ts`](./src/vessel.ts)), `preBootGate` verifies Gen 0's inline TypeScript + `meta.proofDfy` via LemmaScript and Dafny **before** spawning Gen 0's Worker. Only once `spawnWorker(0)` reports `ready` does `gen0.committed` flip to `true`.
2. Host calls `vessel.runStep(1, { moduleId: "agent", exportName: "runAndReflect" }, { requests: [10, 10, 10], budget: 12 })`.
   - `canStartStep` pins `Step #1` for Session `1` onto `genId = 0`.
   - Inside Worker 0, `agent.runAndReflect` invokes `proto:allocator` (`cap.call("protocol.invoke", ...)`), receiving `[10, 2, 0]`, and writes the result to durable Session 1 cell `history` (checked by `canApplyLiveEffect`).
3. `agent.runAndReflect` checks its own result, detects starvation (`requests[2] === 10` got `0`), reads its current blueprint via `cap.call("blueprint.get")`, and initiates `cap.call("evolve", { blueprint: nextBp })` across a pre-seeded candidate repertoire in Session 1 state (no LLM runs in the deterministic demo):
   - `alloc-zeros`: passes `preBootGate` (`preBootPassed = true`), boots shadow Worker, fails `shadowGate` (`rejected_shadow`), shadow Worker terminated.
   - `alloc-hybrid-nonmono`: fails `preBootGate` (`ProveMonotonic` refuted by Dafny), **zero shadow Worker booted** (`rejected_preboot`).
   - `alloc-smuggler` / `alloc-broken-helper`: rejected at `preBootGate` before Worker boot.
   - `alloc-equal-share-v3`: passes `preBootGate` (0 errors, 0 assumes) and `shadowGate` (`[4,4,4]`, `[2,4,4]`, `[2,2,2,2]`), atomically commits as the new active generation!
4. `Step #1` finishes cleanly on its RCU-pinned Gen 0. On Turn 2, `runStep` pins to the newly committed generation, receives `[4, 4, 4]`, observes zero starvation, and triggers no further evolution.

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

1. Define an immutable host harness `obligation.dfy` (`include "candidate.dfy"`) stating your obligations over the required export.
2. Supply a `preBootGate` in `new Vessel(bp0, { preBootGate, shadowGate })` that:
   - locates the `proto:my-policy` contributor in `blueprint.contributions`,
   - checks `contrib.exportName` matches the exact function proved in `obligation.dfy`,
   - extracts `mod.source` (`lang: "ts"`) and `mod.meta?.proofDfy`,
   - runs `lsc gen`, `lsc gen-check`, axiom/purity audit, and `dafny verify --verify-included-files obligation.dfy`.
3. Supply a `shadowGate` for empirical / performance / utility checks that live outside formal soundness.

---

## 4. Verification Commands

```bash
npm run typecheck       # TypeScript strict typecheck across src/, examples/, tests/
npm run verify:dafny    # lsc gen-check + axiom check + dafny verify proofs/src/kernel.dfy
npm run verify:quint    # lemmascript-quint check + Quint sim + 3 negative controls
npm run verify:tlc      # Exhaustive TLC (20.5M states) + 3 TLC negative controls
npm run test:mbt        # Live Quint MBT conformance against real Node 24 Workers (40 traces)
npm run test:core       # 9 core runtime, TOCTOU, shutdown, concurrent-boot, aborted-commit & security tests
npm run test:allocator  # Proof-carrying allocator 2x2 matrix, export-binding, shell-pinning & self-reflection
npm run demo            # Self-reflective allocator demonstration
npm run verify          # Run all CI checks (excluding TLC)
```
