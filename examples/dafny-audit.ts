/**
 * Preliminary text checks for the candidate language subset. Scan left to
 * right to handle comments and literals in source order. Dafny separately
 * audits the staged proof files before the gate accepts a candidate.
 */

import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";

export type StripResult = { ok: true; clean: string } | { ok: false; error: string };

/**
 * Blank out comments. Fails closed on unterminated comments and string literals.
 *  - "dafny": block comments nest; string and char literals are emptied; verbatim strings rejected.
 *  - "ts": literals are kept (so forbidden words inside them are still seen), as are `//@` annotations.
 */
export function stripComments(src: string, lang: "dafny" | "ts"): StripResult {
  const dfy = lang === "dafny";
  let out = "";
  let i = 0;
  while (i < src.length) {
    const ch = src[i]!;
    const two = src.slice(i, i + 2);
    if (two === "//") {
      const nl = src.indexOf("\n", i);
      const end = nl < 0 ? src.length : nl;
      if (!dfy && src[i + 2] === "@") out += src.slice(i, end);
      i = end;
    } else if (two === "/*") {
      let depth = 1;
      i += 2;
      while (i < src.length && depth > 0) {
        const t = src.slice(i, i + 2);
        if (t === "*/") {
          depth--;
          i += 2;
        } else if (dfy && t === "/*") {
          depth++;
          i += 2;
        } else {
          i++;
        }
      }
      if (depth > 0) return { ok: false, error: "Unterminated block comment" };
      out += " ";
    } else if (dfy && two === '@"') {
      return { ok: false, error: 'Verbatim @"..." strings forbidden in candidate Dafny' };
    } else if (ch === '"' || (!dfy && (ch === "'" || ch === "`"))) {
      let j = i + 1;
      while (j < src.length && src[j] !== ch && (ch === "`" || src[j] !== "\n")) j += src[j] === "\\" ? 2 : 1;
      if (src[j] !== ch) return { ok: false, error: "Unterminated string literal" };
      out += dfy ? '""' : src.slice(i, j + 1);
      i = j + 1;
    } else if (dfy && ch === "'" && !/[\w'?]/.test(src[i - 1] ?? "")) {
      // Char literal. A quote after an identifier character is part of a name such as `xs'`.
      const m = /^'(?:\\[^\n][^'\n]*|[^'\\\n]{1,2})'/.exec(src.slice(i, i + 16));
      if (!m) return { ok: false, error: "Malformed character literal" };
      out += "''";
      i += m[0].length;
    } else {
      out += ch;
      i++;
    }
  }
  return { ok: true, clean: out };
}

/**
 * Pass all files explicitly. Dafny 4.11 skips files reached only via include.
 * Ordinary audit exits zero even with findings. Compare against an empty text
 * report so the process status decides acceptance independently of CLI wording.
 */
export function auditAxiomFree(
  dafnyBin: string,
  files: readonly string[],
  opts: { cwd: string; timeoutMs: number },
): string | null {
  if (files.length === 0) return "No Dafny files to audit";
  let dir: string | undefined;
  try {
    dir = mkdtempSync(resolve(opts.cwd, ".dafny-audit-"));
    const report = join(dir, "empty.txt");
    writeFileSync(report, "", { flag: "wx" });
    const r = spawnSync(dafnyBin, ["audit", ...files, "--report-file", report, "--compare-report"], {
      cwd: opts.cwd, encoding: "utf8", timeout: opts.timeoutMs,
    });
    if (r.error) return `dafny audit failed: ${r.error.message}`;
    if (r.status === 0) return null;

    // Dafny 4.11 writes the actual report here on mismatch. Use it only for diagnostics.
    const actual = report + ".expect";
    const findings = existsSync(actual) ? readFileSync(actual, "utf8").trim() : "";
    const output = `${r.stdout ?? ""}\n${r.stderr ?? ""}`.trim();
    return `dafny audit failed (${r.status ?? r.signal})\n${findings || output}`;
  } catch (err) {
    return `dafny audit failed: ${String(err)}`;
  } finally {
    if (dir) rmSync(dir, { recursive: true, force: true });
  }
}
