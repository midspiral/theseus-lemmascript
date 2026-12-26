//@ backend dafny

/**
 * Open-Protocol Registry, Capability Attenuation, Owner-Keyed Retraction,
 * and Order-Independent Resolution for Theseus.
 *
 * Verified unbounded in LemmaScript (Dafny):
 * - Monotone capability attenuation (`attenuateCaps`, `canProposeGenerationCaps`)
 * - Exact owner-keyed retraction without hand-written undo closures
 * - Referential well-formedness across modules, protocols, and symbolic contributions
 * - Permutation-preserving priority-chain resolution (`perm(...)`)
 */

export type MergePolicy = "unique" | "keyed-map" | "priority-chain" | "handler-stack";

export interface SymbolicRef {
  moduleId: string;
  version: number;
  exportName: string;
}

export interface ProtocolDef {
  id: string;
  owner: string;
  policy: MergePolicy;
  requiredCap: string;
}

export interface Contribution {
  id: string;
  protocolId: string;
  owner: string;
  priority: number;
  target: SymbolicRef;
}

export interface ModuleSpec {
  id: string;
  version: number;
  caps: Set<string>;
}

/** Monotone set intersection of capabilities: granted <= parent. */
export function attenuateCaps(parentCaps: Set<string>, requestedCaps: Set<string>): Set<string> {
  //@ verify
  //@ ensures forall(c, \result.has(c) <==> (parentCaps.has(c) && requestedCaps.has(c)))
  //@ ensures forall(c, \result.has(c) ==> parentCaps.has(c))
  const out = new Set<string>();
  for (const c of requestedCaps) {
    if (parentCaps.has(c)) {
      out.add(c);
    }
  }
  return out;
}

/** Check whether `callerCaps` authorizes `requiredCap` (empty string means public). */
export function hasCapability(callerCaps: Set<string>, requiredCap: string): boolean {
  //@ verify
  //@ ensures \result === (requiredCap === "" || callerCaps.has(requiredCap))
  return requiredCap === "" || callerCaps.has(requiredCap);
}

/** Check monotone capability non-escalation for a single module in a proposed generation. */
export function moduleCapsSafe(
  proposerCaps: Set<string>,
  moduleCaps: Set<string>,
  proposeCap: string,
  rootCap: string,
): boolean {
  //@ verify
  //@ ensures \result === (proposerCaps.has(proposeCap) && !moduleCaps.has(rootCap) && forall(c, moduleCaps.has(c) ==> proposerCaps.has(c)))
  if (!proposerCaps.has(proposeCap)) return false;
  if (moduleCaps.has(rootCap)) return false;
  for (const c of moduleCaps) {
    if (!proposerCaps.has(c)) return false;
  }
  return true;
}

/** Check monotone capability non-escalation across all modules in a proposed generation. */
export function generationCapsSafe(
  proposerCaps: Set<string>,
  mods: ModuleSpec[],
  proposeCap: string,
  rootCap: string,
): boolean {
  //@ verify
  //@ type i nat
  //@ ensures \result ==> forall(i, 0 <= i && i < mods.length ==> (proposerCaps.has(proposeCap) && !mods[i].caps.has(rootCap)))
  //@ ensures \result ==> forall(i, c, 0 <= i && i < mods.length && mods[i].caps.has(c) ==> proposerCaps.has(c))
  //@ ensures !\result ==> exists(i, 0 <= i && i < mods.length && (!proposerCaps.has(proposeCap) || mods[i].caps.has(rootCap) || exists(c, mods[i].caps.has(c) && !proposerCaps.has(c))))
  let i = 0;
  while (i < mods.length) {
    //@ invariant 0 <= i && i <= mods.length
    //@ invariant forall(j, 0 <= j && j < i ==> (proposerCaps.has(proposeCap) && !mods[j].caps.has(rootCap)))
    //@ invariant forall(j, c, 0 <= j && j < i && mods[j].caps.has(c) ==> proposerCaps.has(c))
    //@ decreases mods.length - i
    if (!moduleCapsSafe(proposerCaps, mods[i].caps, proposeCap, rootCap)) {
      return false;
    }
    i = i + 1;
  }
  return true;
}

/** Find index of module with `id === moduleId`, or -1 if absent. */
export function findModuleIndex(mods: ModuleSpec[], moduleId: string): number {
  //@ verify
  //@ type i nat
  //@ ensures \result === -1 || (0 <= \result && \result < mods.length && mods[\result].id === moduleId)
  //@ ensures \result === -1 ==> forall(i, 0 <= i && i < mods.length ==> mods[i].id !== moduleId)
  let i = 0;
  while (i < mods.length) {
    //@ invariant 0 <= i && i <= mods.length
    //@ invariant forall(j, 0 <= j && j < i ==> mods[j].id !== moduleId)
    //@ decreases mods.length - i
    if (mods[i].id === moduleId) return i;
    i = i + 1;
  }
  return -1;
}

/** Find index of protocol with `id === protocolId`, or -1 if absent. */
export function findProtocolIndex(protos: ProtocolDef[], protocolId: string): number {
  //@ verify
  //@ type i nat
  //@ ensures \result === -1 || (0 <= \result && \result < protos.length && protos[\result].id === protocolId)
  //@ ensures \result === -1 ==> forall(i, 0 <= i && i < protos.length ==> protos[i].id !== protocolId)
  let i = 0;
  while (i < protos.length) {
    //@ invariant 0 <= i && i <= protos.length
    //@ invariant forall(j, 0 <= j && j < i ==> protos[j].id !== protocolId)
    //@ decreases protos.length - i
    if (protos[i].id === protocolId) return i;
    i = i + 1;
  }
  return -1;
}

/** Pure membership predicate: some module in `mods` has `id === moduleId`. */
export function hasModule(mods: ModuleSpec[], moduleId: string): boolean {
  //@ verify
  //@ ensures \result === exists(m, 0 <= m && m < mods.length && mods[m].id === moduleId)
  if (mods.length === 0) return false;
  if (mods[0].id === moduleId) return true;
  return hasModule(mods.slice(1), moduleId);
}

/** Pure membership predicate: some protocol in `protos` has `id === protocolId`. */
export function hasProtocol(protos: ProtocolDef[], protocolId: string): boolean {
  //@ verify
  //@ ensures \result === exists(p, 0 <= p && p < protos.length && protos[p].id === protocolId)
  if (protos.length === 0) return false;
  if (protos[0].id === protocolId) return true;
  return hasProtocol(protos.slice(1), protocolId);
}

/** Pure membership predicate: some module in `mods` has `id === moduleId` and `version === version`. */
export function hasModuleVersion(mods: ModuleSpec[], moduleId: string, version: number): boolean {
  //@ verify
  //@ ensures \result === exists(m, 0 <= m && m < mods.length && mods[m].id === moduleId && mods[m].version === version)
  if (mods.length === 0) return false;
  if (mods[0].id === moduleId && mods[0].version === version) return true;
  return hasModuleVersion(mods.slice(1), moduleId, version);
}

/** Count contributions targeting `protocolId`. */
export function countProtocolContributions(contribs: Contribution[], protocolId: string): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= contribs.length
  if (contribs.length === 0) return 0;
  return (contribs[0].protocolId === protocolId ? 1 : 0) + countProtocolContributions(contribs.slice(1), protocolId);
}

/** Count contributions owned by `owner`. */
export function countOwnerContributions(contribs: Contribution[], owner: string): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= contribs.length
  if (contribs.length === 0) return 0;
  return (contribs[0].owner === owner ? 1 : 0) + countOwnerContributions(contribs.slice(1), owner);
}

/** Count contributions NOT owned by `owner`. */
export function countOtherOwnerContributions(contribs: Contribution[], owner: string): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= contribs.length
  if (contribs.length === 0) return 0;
  return (contribs[0].owner !== owner ? 1 : 0) + countOtherOwnerContributions(contribs.slice(1), owner);
}

/**
 * Owner-keyed relational retraction of contributions:
 * Removes every contribution owned by `owner` and leaves all other owners'
 * contributions intact — structural temporal composability with zero undo closures.
 */
export function retractOwnerContributions(contribs: Contribution[], owner: string): Contribution[] {
  //@ verify
  //@ ensures \result.length <= contribs.length
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i].owner !== owner)
  //@ ensures countOwnerContributions(\result, owner) === 0
  //@ ensures countOtherOwnerContributions(\result, owner) === countOtherOwnerContributions(contribs, owner)
  //@ ensures forall(i, 0 <= i && i < \result.length ==> contribs.includes(\result[i]))
  //@ ensures forall(i, 0 <= i && i < contribs.length && contribs[i].owner !== owner ==> \result.includes(contribs[i]))
  if (contribs.length === 0) return [];
  const h = contribs[0];
  const rest = retractOwnerContributions(contribs.slice(1), owner);
  if (h.owner === owner) return rest;
  return [h, ...rest];
}

/** Owner-keyed relational retraction of open protocol definitions. */
export function retractOwnerProtocols(protos: ProtocolDef[], owner: string): ProtocolDef[] {
  //@ verify
  //@ ensures \result.length <= protos.length
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i].owner !== owner)
  //@ ensures forall(i, 0 <= i && i < \result.length ==> protos.includes(\result[i]))
  //@ ensures forall(i, 0 <= i && i < protos.length && protos[i].owner !== owner ==> \result.includes(protos[i]))
  if (protos.length === 0) return [];
  const h = protos[0];
  const rest = retractOwnerProtocols(protos.slice(1), owner);
  if (h.owner === owner) return rest;
  return [h, ...rest];
}

/** Check that all module IDs in `mods` are unique. */
export function uniqueModuleIds(mods: ModuleSpec[]): boolean {
  //@ verify
  //@ type i nat
  //@ type j nat
  //@ ensures \result === forall(i, j, 0 <= i && i < j && j < mods.length ==> mods[i].id !== mods[j].id)
  let i = 0;
  while (i < mods.length) {
    //@ invariant 0 <= i && i <= mods.length
    //@ invariant forall(a, b, 0 <= a && a < i && a < b && b < mods.length ==> mods[a].id !== mods[b].id)
    //@ decreases mods.length - i
    let j = i + 1;
    while (j < mods.length) {
      //@ invariant i + 1 <= j && j <= mods.length
      //@ invariant forall(b, i < b && b < j ==> mods[i].id !== mods[b].id)
      //@ decreases mods.length - j
      if (mods[i].id === mods[j].id) return false;
      j = j + 1;
    }
    i = i + 1;
  }
  return true;
}

/** Check that all protocol IDs in `protos` are unique. */
export function uniqueProtocolIds(protos: ProtocolDef[]): boolean {
  //@ verify
  //@ type i nat
  //@ type j nat
  //@ ensures \result === forall(i, j, 0 <= i && i < j && j < protos.length ==> protos[i].id !== protos[j].id)
  let i = 0;
  while (i < protos.length) {
    //@ invariant 0 <= i && i <= protos.length
    //@ invariant forall(a, b, 0 <= a && a < i && a < b && b < protos.length ==> protos[a].id !== protos[b].id)
    //@ decreases protos.length - i
    let j = i + 1;
    while (j < protos.length) {
      //@ invariant i + 1 <= j && j <= protos.length
      //@ invariant forall(b, i < b && b < j ==> protos[i].id !== protos[b].id)
      //@ decreases protos.length - j
      if (protos[i].id === protos[j].id) return false;
      j = j + 1;
    }
    i = i + 1;
  }
  return true;
}

/** Check that contribution IDs are unique within each protocol (`(protocolId, id)` is a key). */
export function uniqueContributionIds(contribs: Contribution[]): boolean {
  //@ verify
  //@ type i nat
  //@ type j nat
  //@ ensures \result === forall(i, j, 0 <= i && i < j && j < contribs.length ==> !(contribs[i].protocolId === contribs[j].protocolId && contribs[i].id === contribs[j].id))
  let i = 0;
  while (i < contribs.length) {
    //@ invariant 0 <= i && i <= contribs.length
    //@ invariant forall(a, b, 0 <= a && a < i && a < b && b < contribs.length ==> !(contribs[a].protocolId === contribs[b].protocolId && contribs[a].id === contribs[b].id))
    //@ decreases contribs.length - i
    let j = i + 1;
    while (j < contribs.length) {
      //@ invariant i + 1 <= j && j <= contribs.length
      //@ invariant forall(b, i < b && b < j ==> !(contribs[i].protocolId === contribs[b].protocolId && contribs[i].id === contribs[b].id))
      //@ decreases contribs.length - j
      if (contribs[i].protocolId === contribs[j].protocolId && contribs[i].id === contribs[j].id) {
        return false;
      }
      j = j + 1;
    }
    i = i + 1;
  }
  return true;
}

/**
 * Full referential well-formedness of a generation's open-protocol graph:
 *  1. Unique module IDs, unique protocol IDs, and unique `(protocolId, id)` contribution keys;
 *  2. Every protocol owner exists in `mods`;
 *  3. Every contribution references an existing protocol, an existing owner module
 *     that holds the protocol's `requiredCap`, and a loaded `(target.moduleId, target.version)` in `mods`;
 *  4. Every `"unique"` protocol has at most 1 contribution.
 */
export function generationWellFormed(
  mods: ModuleSpec[],
  protos: ProtocolDef[],
  contribs: Contribution[],
): boolean {
  //@ verify
  //@ type p nat
  //@ type c nat
  //@ ensures \result ==> forall(i, j, 0 <= i && i < j && j < mods.length ==> mods[i].id !== mods[j].id)
  //@ ensures \result ==> forall(i, j, 0 <= i && i < j && j < protos.length ==> protos[i].id !== protos[j].id)
  //@ ensures \result ==> forall(i, j, 0 <= i && i < j && j < contribs.length ==> !(contribs[i].protocolId === contribs[j].protocolId && contribs[i].id === contribs[j].id))
  //@ ensures \result ==> forall(p, 0 <= p && p < protos.length ==> hasModule(mods, protos[p].owner))
  //@ ensures \result ==> forall(p, 0 <= p && p < protos.length && protos[p].policy === "unique" ==> countProtocolContributions(contribs, protos[p].id) <= 1)
  //@ ensures \result ==> forall(c, 0 <= c && c < contribs.length ==> hasProtocol(protos, contribs[c].protocolId))
  //@ ensures \result ==> forall(c, 0 <= c && c < contribs.length ==> hasModule(mods, contribs[c].owner))
  //@ ensures \result ==> forall(c, 0 <= c && c < contribs.length ==> hasModuleVersion(mods, contribs[c].target.moduleId, contribs[c].target.version))
  if (!uniqueModuleIds(mods)) return false;
  if (!uniqueProtocolIds(protos)) return false;
  if (!uniqueContributionIds(contribs)) return false;

  let p = 0;
  while (p < protos.length) {
    //@ invariant 0 <= p && p <= protos.length
    //@ invariant forall(k, 0 <= k && k < p ==> hasModule(mods, protos[k].owner))
    //@ invariant forall(k, 0 <= k && k < p && protos[k].policy === "unique" ==> countProtocolContributions(contribs, protos[k].id) <= 1)
    //@ decreases protos.length - p
    if (findModuleIndex(mods, protos[p].owner) < 0) return false;
    if (protos[p].policy === "unique" && countProtocolContributions(contribs, protos[p].id) > 1) {
      return false;
    }
    p = p + 1;
  }

  let c = 0;
  while (c < contribs.length) {
    //@ invariant 0 <= c && c <= contribs.length
    //@ invariant forall(k, 0 <= k && k < c ==> hasProtocol(protos, contribs[k].protocolId))
    //@ invariant forall(k, 0 <= k && k < c ==> hasModule(mods, contribs[k].owner))
    //@ invariant forall(k, 0 <= k && k < c ==> hasModuleVersion(mods, contribs[k].target.moduleId, contribs[k].target.version))
    //@ decreases contribs.length - c
    const contrib = contribs[c];
    const pIdx = findProtocolIndex(protos, contrib.protocolId);
    if (pIdx < 0) return false;
    const ownerIdx = findModuleIndex(mods, contrib.owner);
    if (ownerIdx < 0) return false;
    if (!hasCapability(mods[ownerIdx].caps, protos[pIdx].requiredCap)) return false;
    const targetIdx = findModuleIndex(mods, contrib.target.moduleId);
    if (targetIdx < 0) return false;
    if (mods[targetIdx].version !== contrib.target.version) return false;
    c = c + 1;
  }

  return true;
}

/** Filter contributions belonging to `protocolId`. */
export function filterProtocolContributions(contribs: Contribution[], protocolId: string): Contribution[] {
  //@ verify
  //@ ensures \result.length === countProtocolContributions(contribs, protocolId)
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i].protocolId === protocolId)
  if (contribs.length === 0) return [];
  const h = contribs[0];
  const rest = filterProtocolContributions(contribs.slice(1), protocolId);
  if (h.protocolId === protocolId) return [h, ...rest];
  return rest;
}

/** Insert a single contribution into a priority-descending array while preserving permutation. */
export function insertByPriorityDesc(sorted: Contribution[], item: Contribution): Contribution[] {
  //@ verify
  //@ ensures \result.length === sorted.length + 1
  //@ ensures perm(\result, [item].concat(sorted))
  //@ ensures forall(i, j, 0 <= i && i < j && j < sorted.length ==> sorted[i].priority >= sorted[j].priority) ==> forall(i, j, 0 <= i && i < j && j < \result.length ==> \result[i].priority >= \result[j].priority)
  if (sorted.length === 0) return [item];
  if (item.priority >= sorted[0].priority) {
    return [item, ...sorted];
  }
  return [sorted[0], ...insertByPriorityDesc(sorted.slice(1), item)];
}

/** Sort contributions descending by `priority`, preserving exact multiset (`perm`). */
export function sortByPriorityDesc(items: Contribution[]): Contribution[] {
  //@ verify
  //@ ensures \result.length === items.length
  //@ ensures perm(\result, items)
  //@ ensures forall(i, j, 0 <= i && i < j && j < \result.length ==> \result[i].priority >= \result[j].priority)
  if (items.length === 0) return [];
  const rest = sortByPriorityDesc(items.slice(1));
  return insertByPriorityDesc(rest, items[0]);
}

/**
 * Resolve a protocol's contributions into a priority-descending chain.
 * Proves:
 *  - exact cardinality (`countProtocolContributions`),
 *  - every element targets `protocolId`,
 *  - priority-descending order, and
 *  - exact multiset preservation (`perm`) with the filtered contributions.
 */
export function resolvePriorityChain(contribs: Contribution[], protocolId: string): Contribution[] {
  //@ verify
  //@ ensures \result.length === countProtocolContributions(contribs, protocolId)
  //@ ensures perm(\result, filterProtocolContributions(contribs, protocolId))
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i].protocolId === protocolId)
  //@ ensures forall(i, j, 0 <= i && i < j && j < \result.length ==> \result[i].priority >= \result[j].priority)
  const matching = filterProtocolContributions(contribs, protocolId);
  return sortByPriorityDesc(matching);
}
