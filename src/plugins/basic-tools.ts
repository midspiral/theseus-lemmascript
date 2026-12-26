import type { PluginCapProxy } from "../runtime/types.ts";

/**
 * Generation-0 user-space plugin: `basic-tools`
 * Contributes `read_note` (requires `cap:fs-read`) and `slow_analyze` (cancellable via `cap.signal`).
 */

export async function readNote(payload: { path: string }, cap: PluginCapProxy) {
  const content = await cap.call<string | null>("note.read", { path: payload.path });
  return { path: payload.path, content, servedByGen: cap.genId };
}

export async function slowAnalyze(payload: { delayMs?: number }, cap: PluginCapProxy) {
  const delayMs = Number(payload.delayMs ?? 50);
  await new Promise<void>((resolve, reject) => {
    const timer = setTimeout(resolve, delayMs);
    const onAbort = () => {
      clearTimeout(timer);
      reject(new Error("slow_analyze aborted"));
    };
    if (cap.signal.aborted) {
      onAbort();
      return;
    }
    cap.signal.addEventListener("abort", onAbort, { once: true });
  });
  return { analyzed: true, delayMs, servedByGen: cap.genId };
}
