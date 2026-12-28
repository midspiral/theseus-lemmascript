# The Story of Theseus

## What Theseus actually is

Theseus is a tiny host (`src/`) that runs live code inside a Worker and lets that code propose replacements for itself. Before a replacement can go live, it has to pass **two host gates**:
1. **Before booting (`preBootGate`):** a formal proof check (Dafny).
2. **In an isolated shadow Worker (`shadowGate`):** concrete runtime tests.

And the host always keeps an unbrickable **rollback** back to earlier versions.

Everything else in the repo is **three steps up one single question**: *how do you let a running system change itself safely?*

---

## Step 1 (`examples/allocator`) — Changing code, then changing the rules

- **Changing code:** Start with a greedy allocator that obeys basic safety (never exceed budget, more budget never hurts anyone), notice it starves someone (`[10, 2, 0]`), and swap in a fairer one (`[4, 4, 4]`). Dafny catches sneaky replacements that pass every test case yet break monotonicity.
- **Changing the rules (the "ratchet"):** Next, the running system can **tighten its own specification** for all future replacements (`P0 → P1 → P2`). Once tightened, it can't weaken the rules back down — only the host operator calling `rollback()` can relax them.

---

## Step 2 (`examples/noninterference`) — Wait: does verifying every version verify *switching* between versions?

Switch to a confidentiality rule: a database mixes **public** and **secret** records. Changing secret records must never change what a public user sees (**non-interference**).

Here is the surprise:
- Suppose version A (`return []`) is 100% proved secret-free.
- Suppose version B (`return all matching public records`) is 100% proved secret-free.
- **Switching from A to B can still leak a secret.**
  - If the **trigger** says *"upgrade once the database has > 3 records"*, an attacker sees `[]` vs. `[10]` on the next query and learns there were hidden secret records.
  - Even if the trigger is *also* proved secret-free, a **veto-only gate** (*"defer upgrades while a secret is present"*) still leaks: two runs start on A, end on B, get the exact same input on step 2 after the secret is gone, and return `[10]` vs. `[]` because one upgraded earlier than the other.

So **verifying every version isn't enough**: the *code*, the *trigger*, and the *admission gate* all have to ignore secrets.

**Then comes a twist:** What happens if you ratchet the spec all the way up to `P2` (*"must return every matching public record"*)?
- Under `P0` or `P1`, there is **wiggle room** — multiple different answers are legal (`[]` vs. `[10]` vs. `[10, 25]`). That wiggle room is what lets switching versions smuggle a secret.
- Under `P2`, there is **zero wiggle room** — only one answer is legal for any input. Even if the trigger or gate cheats and peeks at secrets, every version allowed past Dafny gives the exact same answer, so the leak vanishes. You can still refactor code underneath (say recursive → accumulator), and no stronger spec is even possible (`P2` is **maximal**).
- Roll back from `P2` to `P1`, wiggle room comes back, and the leak comes right back.

---

## Step 3 (`examples/observational`) — Wait: is `P2` really the end of the road?

**Only if the attacker can only see the return value.**

What if the observer can also see **how many steps the query took (`cost`)**?

Immediately, two things break even though `P2` was "maximal" and "leak-proof" in Step 2:
1. **A normal linear scan leaks through `cost`:** It returns the exact right public answer (`P2`), yet takes 1 step on 1 public record and 4 steps when 3 hidden secrets are present.
2. **Even individually cost-safe versions leak when you switch between them:** Fix #1 by requiring `cost` not to depend on secrets (`P2_CostNI`), achieved by padding every query up to a fixed step budget (for stores up to 8 records). Now suppose you have two individually cost-safe versions — one padded to **8 steps**, one padded to **12 steps**. Neither leaks secrets on its own. Yet switching from 8-step to 12-step when a secret is present leaks again: the returned lists are identical (`[10, 25]`), while the observed costs diverge (`8` vs. `12`).

**Why?** Because once `cost` becomes observable, `P2` is no longer maximal — there is new wiggle room along the `cost` axis.

**And how does the ratchet respond?** It climbs one more rung to **`P3_FixedCost8`** (*"return every matching public record AND take exactly 8 steps"*):
- Now the 12-step version is rejected before booting.
- You can *still* swap between two genuinely different algorithms (recursive vs. accumulator) as long as both take 8 steps — so the code stays changeable — while the cost leak closes again.
- And rolling back from `P3` to `P2_CostNI` re-opens the 8-vs-12 cost leak.

---

## The whole story in three lines

1. **Step 1:** A live system can safely change its code *and* ratchet its own rules upward.
2. **Step 2:** Under reflection, wiggle room in the rules lets *which version runs* (or *when* it upgrades) leak secrets; ratcheting to a tight spec (`P2`) removes wiggle room and closes that channel.
3. **Step 3:** "Tight / maximal" is always **relative to what the observer can see** — adding a new observation (step count) creates fresh wiggle room, re-opens the evolution leak, and requires ratcheting along the new axis (`P3`).
