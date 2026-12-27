import { parentPort, workerData } from "node:worker_threads";
import { stripTypeScriptTypes } from "node:module";
import { pathToFileURL } from "node:url";

if (!parentPort) {
  throw new Error("src/worker.mjs must run inside a Node Worker Thread");
}

const { genId, modules, requiredExports } = workerData;

const CAP_CANCELLED = Symbol("theseus.cap.cancelled");
function cancelledErr(msg) {
  const err = new Error(msg);
  err[CAP_CANCELLED] = true;
  return err;
}

process.on("unhandledRejection", (reason) => {
  if (reason && typeof reason === "object" && reason[CAP_CANCELLED] === true) return;
  throw reason;
});

/** @type {Map<string, Record<string, Function>>} */
const loaded = new Map();
/** @type {Map<number, { invokeId: number; resolve: (v: unknown) => void; reject: (e: Error) => void }>} */
const pendingCaps = new Map();
/** @type {Map<number, AbortController>} */
const activeAborts = new Map();
let nextCapCallId = 1;

function finishPendingCaps(invokeId, rejectReason) {
  for (const [callId, entry] of pendingCaps.entries()) {
    if (entry.invokeId === invokeId) {
      pendingCaps.delete(callId);
      if (rejectReason) entry.reject(cancelledErr(rejectReason));
    }
  }
}

function makeCapProxy(moduleId, sessionId, invokeId, shadow, signal) {
  return Object.freeze({
    genId,
    sessionId,
    shadow,
    moduleId,
    signal,
    call(op, args = {}) {
      if (signal.aborted) return Promise.reject(cancelledErr("Invocation aborted"));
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
        if (mod.lang !== undefined && mod.lang !== "js" && mod.lang !== "ts") {
          throw new Error(`Module "${mod.id}" has unsupported lang "${String(mod.lang)}"`);
        }
        const code =
          mod.lang === "ts"
            ? stripTypeScriptTypes(mod.source, { mode: "strip" })
            : mod.source;
        const b64 = Buffer.from(code, "utf8").toString("base64");
        ns = await import(`data:text/javascript;base64,${b64}`);
      } else if (typeof mod.filePath === "string") {
        ns = await import(`${pathToFileURL(mod.filePath).href}?gen=${genId}`);
      } else {
        throw new Error(`Module "${mod.id}" must provide either source or filePath`);
      }
      loaded.set(mod.id, ns);
    }

    for (const req of requiredExports) {
      const ns = loaded.get(req.moduleId);
      if (!ns || typeof ns[req.exportName] !== "function") {
        throw new Error(
          `Contribution "${req.contribId}" (${req.protocolId}) missing export ${req.moduleId}.${req.exportName}`,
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
    const entry = pendingCaps.get(msg.res.callId);
    if (!entry) return;
    pendingCaps.delete(msg.res.callId);
    if (msg.res.ok) {
      entry.resolve(msg.res.value);
    } else {
      const ctrl = activeAborts.get(entry.invokeId);
      const errText = msg.res.error ?? "Capability call failed";
      const isCancelled = !ctrl || ctrl.signal.aborted || errText.includes("aborted/fenced");
      entry.reject(isCancelled ? cancelledErr(errText) : new Error(errText));
    }
    return;
  }

  if (msg.type === "abort") {
    const ctrl = activeAborts.get(msg.invokeId);
    if (ctrl && !ctrl.signal.aborted) ctrl.abort(new Error("Invocation aborted"));
    finishPendingCaps(msg.invokeId, "Invocation aborted");
    return;
  }

  if (msg.type === "invoke") {
    const { invokeId, moduleId, exportName, payload, sessionId, shadow } = msg;
    const ctrl = new AbortController();
    activeAborts.set(invokeId, ctrl);
    try {
      const ns = loaded.get(moduleId);
      const fn = ns?.[exportName];
      if (typeof fn !== "function") {
        throw new Error(`Missing export ${moduleId}.${exportName} in gen ${genId}`);
      }
      const cap = makeCapProxy(moduleId, sessionId, invokeId, Boolean(shadow), ctrl.signal);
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
      finishPendingCaps(invokeId, null);
    }
  }
});

boot();
