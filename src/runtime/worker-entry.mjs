import { parentPort, workerData } from "node:worker_threads";
import { pathToFileURL } from "node:url";

if (!parentPort) {
  throw new Error("worker-entry.mjs must be launched inside a Node Worker Thread");
}

const { genId, isShadow, modules } = workerData;

/** @type {Map<string, Record<string, Function>>} */
const loadedModules = new Map();

/** @type {Map<number, { resolve: (v: unknown) => void; reject: (e: Error) => void }>} */
const pendingCaps = new Map();
let nextCapCallId = 1;

/** @type {Map<number, AbortController>} */
const activeAborts = new Map();

function makeCapProxy(moduleId, sessionId, invokeIsShadow, signal) {
  return Object.freeze({
    genId,
    sessionId,
    isShadow: invokeIsShadow,
    moduleId,
    signal,
    call(op, args = {}) {
      if (signal.aborted) {
        return Promise.reject(new Error("Step aborted"));
      }
      const callId = nextCapCallId++;
      return new Promise((resolve, reject) => {
        pendingCaps.set(callId, { resolve, reject });
        parentPort.postMessage({
          type: "cap_req",
          req: { callId, moduleId, op, args },
        });
      });
    },
  });
}

async function boot() {
  try {
    for (const mod of modules) {
      let ns;
      if (typeof mod.source === "string") {
        const b64 = Buffer.from(mod.source, "utf8").toString("base64");
        ns = await import(`data:text/javascript;base64,${b64}`);
      } else if (typeof mod.filePath === "string") {
        const url = pathToFileURL(mod.filePath).href + `?gen=${genId}&v=${mod.version}`;
        ns = await import(url);
      } else {
        throw new Error(`Module "${mod.id}" has neither source nor filePath`);
      }
      loadedModules.set(mod.id, ns);
    }
    parentPort.postMessage({ type: "ready", ok: true });
  } catch (err) {
    parentPort.postMessage({
      type: "ready",
      ok: false,
      error: err instanceof Error ? err.message : String(err),
    });
  }
}

parentPort.on("message", async (msg) => {
  if (msg.type === "cap_res") {
    const pending = pendingCaps.get(msg.res.callId);
    if (!pending) return;
    pendingCaps.delete(msg.res.callId);
    if (msg.res.ok) {
      pending.resolve(msg.res.value);
    } else {
      pending.reject(new Error(msg.res.error ?? "Capability call failed"));
    }
    return;
  }

  if (msg.type === "abort") {
    const ctrl = activeAborts.get(msg.invokeId);
    if (ctrl) ctrl.abort(new Error("Step aborted"));
    return;
  }

  if (msg.type === "invoke") {
    const { invokeId, moduleId, exportName, payload, sessionId } = msg;
    const invokeIsShadow = typeof msg.isShadow === "boolean" ? msg.isShadow : isShadow;
    const ctrl = new AbortController();
    activeAborts.set(invokeId, ctrl);
    try {
      const ns = loadedModules.get(moduleId);
      if (!ns) throw new Error(`Module "${moduleId}" not loaded in generation ${genId}`);
      const fn = ns[exportName];
      if (typeof fn !== "function") {
        throw new Error(`Export "${exportName}" not found on module "${moduleId}" in generation ${genId}`);
      }
      const cap = makeCapProxy(moduleId, sessionId, invokeIsShadow, ctrl.signal);
      const value = await fn(payload, cap);
      parentPort.postMessage({ type: "result", invokeId, ok: true, value });
    } catch (err) {
      parentPort.postMessage({
        type: "result",
        invokeId,
        ok: false,
        aborted: ctrl.signal.aborted,
        error: err instanceof Error ? err.message : String(err),
      });
    } finally {
      activeAborts.delete(invokeId);
    }
  }
});

boot();
