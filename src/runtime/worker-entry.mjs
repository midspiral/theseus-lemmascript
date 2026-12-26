import { parentPort, workerData } from "node:worker_threads";
import { pathToFileURL } from "node:url";

if (!parentPort) {
  throw new Error("worker-entry.mjs must be launched inside a Node Worker Thread");
}

const { genId, isShadow, modules, requiredExports } = workerData;

/**
 * Tag errors originating from cancelled/fenced `cap.call(...)` promises so an unawaited
 * fire-and-forget `cap.call` rejected on cancellation cannot crash the entire Worker Thread,
 * while genuine unhandled plugin bugs still surface normally.
 */
const CAP_CANCELLED_TAG = Symbol("theseus.cap.cancelled");

function makeCancelledCapError(message) {
  const err = new Error(message);
  err[CAP_CANCELLED_TAG] = true;
  return err;
}

process.on("unhandledRejection", (reason) => {
  if (reason && typeof reason === "object" && reason[CAP_CANCELLED_TAG] === true) {
    return;
  }
  throw reason;
});

/** @type {Map<string, Record<string, Function>>} */
const loadedModules = new Map();

/** @type {Map<number, { invokeId: number; resolve: (v: unknown) => void; reject: (e: Error) => void }>} */
const pendingCaps = new Map();
let nextCapCallId = 1;

/** @type {Map<number, AbortController>} */
const activeAborts = new Map();

function rejectPendingCapsForInvoke(invokeId, reason) {
  for (const [callId, entry] of pendingCaps.entries()) {
    if (entry.invokeId === invokeId) {
      pendingCaps.delete(callId);
      entry.reject(makeCancelledCapError(reason));
    }
  }
}

/**
 * Drop pending cap_req entries when an invocation finishes normally without rejecting them,
 * so fire-and-forget (unawaited) `cap.call(...)` promises never trigger unhandled rejections
 * that crash the Worker Thread.
 */
function clearPendingCapsForInvoke(invokeId) {
  for (const [callId, entry] of pendingCaps.entries()) {
    if (entry.invokeId === invokeId) {
      pendingCaps.delete(callId);
    }
  }
}

function makeCapProxy(moduleId, sessionId, invokeId, invokeIsShadow, signal) {
  return Object.freeze({
    genId,
    sessionId,
    isShadow: invokeIsShadow,
    moduleId,
    signal,
    call(op, args = {}) {
      if (signal.aborted) {
        return Promise.reject(makeCancelledCapError("Step aborted"));
      }
      const callId = nextCapCallId++;
      return new Promise((resolve, reject) => {
        pendingCaps.set(callId, { invokeId, resolve, reject });
        parentPort.postMessage({
          type: "cap_req",
          req: { callId, invokeId, moduleId, op, args },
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

    // Verify every symbolic contribution target resolves to an actual exported function at boot time.
    for (const req of requiredExports ?? []) {
      const ns = loadedModules.get(req.moduleId);
      if (!ns) {
        throw new Error(
          `Contribution "${req.contribId}" (${req.protocolId}) references missing module "${req.moduleId}"`,
        );
      }
      if (typeof ns[req.exportName] !== "function") {
        throw new Error(
          `Contribution "${req.contribId}" (${req.protocolId}) references missing export "${req.exportName}" on module "${req.moduleId}"`,
        );
      }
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
      const ctrl = activeAborts.get(pending.invokeId);
      const errText = msg.res.error ?? "Capability call failed";
      const isCancelled = !ctrl || ctrl.signal.aborted || errText.includes("aborted/fenced");
      pending.reject(isCancelled ? makeCancelledCapError(errText) : new Error(errText));
    }
    return;
  }

  if (msg.type === "abort") {
    const ctrl = activeAborts.get(msg.invokeId);
    if (ctrl && !ctrl.signal.aborted) {
      ctrl.abort(new Error("Step aborted"));
    }
    rejectPendingCapsForInvoke(msg.invokeId, "Step aborted");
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
      const cap = makeCapProxy(moduleId, sessionId, invokeId, invokeIsShadow, ctrl.signal);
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
      clearPendingCapsForInvoke(invokeId);
    }
  }
});

boot();
