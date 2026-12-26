import type { GenerationBlueprint, PluginCapProxy, ProtocolIntrospection } from "../runtime/types.ts";

/**
 * Generation-0 user-space plugin: `self-mod`
 *
 * Demonstrates open-ended self-modification from INSIDE user space:
 * - Holds `cap:propose-gen` (and explicitly NOT `cap:root` or `cap:fs-write`).
 * - Can introspect every live open protocol (`inspect_protocols`) and propose
 *   new generations (`propose_evolution`) that mint brand-new protocols the
 *   harness designer never anticipated.
 */

export async function inspectProtocols(_payload: Record<string, unknown>, cap: PluginCapProxy) {
  const protocols = await cap.call<ProtocolIntrospection[]>("protocol.list");
  return { genId: cap.genId, protocols };
}

export async function proposeEvolution(
  payload: { blueprint?: GenerationBlueprint },
  cap: PluginCapProxy,
) {
  if (payload.blueprint) {
    return await cap.call("evolve.propose", { blueprint: payload.blueprint });
  }
  return { ok: false, reason: "No blueprint supplied" };
}
