import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

function crossCheck(baseText, geometricText, terminalText, digest) {
  function parse(text) {
    const lines = text.trim().split("\n");
    const [format, kind, vars, count] = lines.shift().split(/\s+/);
    if (format !== "p" || kind !== "cnf" || Number(vars) !== 278 || Number(count) !== lines.length) throw Error("Invalid DIMACS header");
    return lines.map(line => {
      const row = line.trim().split(/\s+/).map(Number);
      if (row.pop() !== 0 || row.some(x => !x || !Number.isInteger(x) || Math.abs(x) > 278)) throw Error("Invalid DIMACS row");
      return row;
    });
  }
  function propagate(clauses, clauseToFalsify) {
    const facts = new Int8Array(279);
    for (const literal of clauseToFalsify) facts[Math.abs(literal)] = literal > 0 ? -1 : 1;
    while (true) {
      let changed = false;
      for (const row of clauses) {
        let satisfied = false, unassigned = 0, candidate = 0;
        for (const literal of row) {
          const assignment = facts[Math.abs(literal)];
          if (assignment === Math.sign(literal)) { satisfied = true; break; }
          if (!assignment) { unassigned++; candidate = literal; }
          if (unassigned > 1) break;
        }
        if (satisfied || unassigned > 1) continue;
        if (unassigned === 0) return null;
        facts[Math.abs(candidate)] = Math.sign(candidate);
        changed = true;
      }
      if (!changed) return Array.from(facts).join(",");
    }
  }
  const base = parse(baseText), geo = parse(geometricText), terminal = parse(terminalText);
  const sourceHash = digest(baseText);
  if (sourceHash !== "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729" || geo.length !== 44 || terminal.length !== 44) throw Error("Incorrect input data");
  const withTerminal = [...base, ...terminal], all = [...withTerminal, ...geo];
  const subsumingPairs = (first, second) => first.reduce((count, row) => count + second.filter(other => row.every(literal => other.includes(literal))).length, 0);
  let afterTerminal = 0, unchanged = true, withOthers = 0, deletions = 0;
  for (const [i, row] of geo.entries()) {
    const prior = propagate(base, row);
    const next = propagate(withTerminal, row);
    if (next === null) afterTerminal++;
    if (next !== prior) unchanged = false;
    if (propagate([...withTerminal, ...geo.filter((_, j) => j !== i)], row) !== null) withOthers++;
    for (const j of row.keys()) if (propagate(all, row.filter((_, k) => j !== k)) !== null) deletions++;
  }
  return {
    original_sha256: sourceHash, geometric_file_sha256: digest(geometricText), terminal_file_sha256: digest(terminalText),
    geometric_rows: geo.length, terminal_rows: terminal.length,
    terminal_mixed: terminal.filter(row => row.some(x => x > 0) && row.some(x => x < 0)).length,
    terminal_arity: [Math.min(...terminal.map(row => row.length)), Math.max(...terminal.map(row => row.length))],
    pairs: geo.length * terminal.length, geometric_subsumes_terminal: subsumingPairs(geo, terminal), terminal_subsumes_geometric: subsumingPairs(terminal, geo),
    terminal_direct_RUP_on_original: terminal.filter(row => propagate(base, row) === null).length,
    geometric_direct_RUP_after_terminal_additions: afterTerminal, all_geometric_negation_closures_identical_after_adding_terminal: unchanged,
    geometric_still_non_RUP_with_all_other_87_additions: withOthers, proper_seven_literal_deletions_still_non_RUP_with_all_88: deletions
  };
}

const files = process.argv.slice(2);
if (files.length !== 3) throw Error("Usage: node check_cross88.mjs formula.cnf effective44.cnf terminal44-only.cnf");
const [base, geometry, terminals] = files.map(file => readFileSync(file, "utf8"));
console.log(JSON.stringify(crossCheck(base, geometry, terminals, text => createHash("sha256").update(text).digest("hex")), null, 2));
