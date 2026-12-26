import { appendFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import { dirname } from "node:path";
import type { VoyageEvent } from "./types.ts";

/**
 * Durable append-only voyage log + versioned session State Cells.
 * Lives entirely in the protected host control plane—outside plugin worker heaps—
 * so hot-swapping or rolling back generations never discards live session state.
 */
export class DurableVoyageLog {
  private events: VoyageEvent[] = [];
  /** Map<`${sessionId}:${cellName}`, serializable JSON value> */
  private cells = new Map<string, unknown>();
  private readonly filePath?: string;

  constructor(filePath?: string) {
    this.filePath = filePath;
    if (filePath && existsSync(filePath)) {
      const lines = readFileSync(filePath, "utf8").split("\n").filter(Boolean);
      for (const line of lines) {
        const ev = JSON.parse(line) as VoyageEvent;
        this.events.push(ev);
        if (ev.kind === "cell_written" && ev.sessionId !== undefined && ev.detail) {
          const cellName = String(ev.detail.cellName);
          this.cells.set(this.cellKey(ev.sessionId, cellName), structuredClone(ev.detail.value));
        }
      }
    }
  }

  private cellKey(sessionId: number, cellName: string): string {
    return `${sessionId}:${cellName}`;
  }

  append(
    kind: VoyageEvent["kind"],
    fields: { genId?: number; sessionId?: number; detail?: Record<string, unknown> } = {},
  ): VoyageEvent {
    const ev: VoyageEvent = {
      seq: this.events.length + 1,
      ts: Date.now(),
      kind,
      ...fields,
    };
    this.events.push(ev);
    if (this.filePath) {
      mkdirSync(dirname(this.filePath), { recursive: true });
      appendFileSync(this.filePath, JSON.stringify(ev) + "\n", "utf8");
    }
    return ev;
  }

  get length(): number {
    return this.events.length;
  }

  getEvents(): readonly VoyageEvent[] {
    return this.events;
  }

  getRecentTurns(sessionId: number, limit = 10): VoyageEvent[] {
    return this.events
      .filter(e => e.kind === "turn_recorded" && e.sessionId === sessionId)
      .slice(-limit);
  }

  readCell<T = unknown>(sessionId: number, cellName: string): T | undefined {
    const val = this.cells.get(this.cellKey(sessionId, cellName));
    return val === undefined ? undefined : (structuredClone(val) as T);
  }

  writeCell(sessionId: number, cellName: string, value: unknown, genId?: number): void {
    const cloned = structuredClone(value);
    this.cells.set(this.cellKey(sessionId, cellName), cloned);
    this.append("cell_written", {
      sessionId,
      genId,
      detail: { cellName, value: cloned },
    });
  }

  /** Create an isolated read/write copy of cells for speculative shadow replay (never mutates live state!). */
  cloneCellsForShadow(): Map<string, unknown> {
    const copy = new Map<string, unknown>();
    for (const [k, v] of this.cells.entries()) {
      copy.set(k, structuredClone(v));
    }
    return copy;
  }
}
