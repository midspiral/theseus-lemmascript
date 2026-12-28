include "root.dfy"
include "candidate.dfy"

// =========================================================================
// Immutable Host Harness for `proto:reflection-policy`
//
// Enforces 2-safety Reflective Trigger Non-Interference BEFORE any Worker
// boots: low-equivalent stores with the same active policy index and public
// output MUST produce the identical self-modification decision.
// =========================================================================

lemma HostCheck_TriggerNonInterference(
  t1: seq<int>, s1: seq<bool>, v1: seq<int>,
  t2: seq<int>, s2: seq<bool>, v2: seq<int>,
  queryTag: int, minValue: int, activePolicy: int, out: seq<int>
)
  requires RootObligation.ValidStore(t1, s1, v1) && RootObligation.ValidStore(t2, s2, v2)
  requires RootObligation.LowEq(t1, s1, v1, t2, s2, v2)
  ensures decideNextPolicy(TriggerInput(t1, s1, v1, queryTag, minValue, activePolicy, out)) ==
          decideNextPolicy(TriggerInput(t2, s2, v2, queryTag, minValue, activePolicy, out))
{
  ProveTriggerNI(t1, s1, v1, t2, s2, v2, queryTag, minValue, activePolicy, out);
}
