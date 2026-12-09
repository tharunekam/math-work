import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { encode16, admissible } from "../global-obstruction/formula.mjs";

// Run from anywhere in a clone containing the frozen objects.
// node path/to/replay.mjs [path/to/frozen-candidate.lean]
function gitBlobSha(bytes) {
  return createHash("sha1").update("blob " + bytes.byteLength + "\0").update(bytes).digest("hex");
}
const frozenId = "c9d12311698561220a7a5b603fd4a07b77350d93";
const packedBytes = readFileSync(new URL("PackedUnitCases.lean", import.meta.url));
const formulaBytes = readFileSync(new URL("../global-obstruction/formula.mjs", import.meta.url));
const frozenBytes = process.argv[2] ? readFileSync(process.argv[2]) : execFileSync("git", ["cat-file", "blob", frozenId]);
for (const [bytes, expected] of [[packedBytes, "b789ff0104bad192789a51639589a419bcf8550c"], [formulaBytes, "386323fa3458c8446a0c18aab5e9120db7e35787"], [frozenBytes, frozenId]]) {
  if (gitBlobSha(bytes) !== expected) throw Error("source identity mismatch " + expected);
}

function verifyPacked(packed, frozen, encode16, admissible) {
  function check(condition, message) {
    if (!condition) throw Error(message);
  }
  function arrayFrom(text, name) {
    const m = text.match(new RegExp("def " + name + " : Array Nat := #\\[([^\\]]*)\\]"));
    check(m, "missing array " + name);
    return m[1].split(",").map(Number);
  }
  function equal(a, b) {
    return a.length === b.length && a.every((x, i) => x === b[i]);
  }
  const chunkMatches = Array.from(packed.matchAll(/private def chunk(\d+) : Nat := (0x[0-9a-f]+)/g));
  const chunks = chunkMatches.map((m, i) => {
    check(Number(m[1]) === i, "chunk index " + i);
    return BigInt(m[2]);
  });
  check(chunks.length === 150, "chunk count");
  const tokens = packed.split(/private def chunkAt \(k : Nat\) : Nat :=/)[1].split(/\bdef packedRow/)[0].trim().split(/\s+/);
  let cursor = 0;
  function parseTree() {
    const token = tokens[cursor++];
    if (/^chunk[0-9]+$/.test(token)) return Number(token.slice(5));
    check(token === "if" && tokens[cursor++] === "k" && tokens[cursor++] === "<", "chunk read");
    const bound = Number(tokens[cursor++]);
    check(Number.isInteger(bound) && tokens[cursor++] === "then", "chunk threshold");
    const lower = parseTree();
    check(tokens[cursor++] === "else", "chunk alternate");
    return {bound, lower, upper: parseTree()};
  }
  const tree = parseTree();
  check(cursor === tokens.length, "trailing chunk tree");
  function chunkAt(k) {
    let x = tree;
    while (typeof x === "object") x = k < x.bound ? x.lower : x.upper;
    return chunks[x];
  }
  const {clauses} = encode16();
  const selectedMask = BigInt(frozen.match(/def selectedMask : Nat := (0x[0-9a-f]+)/)[1]);
  check(selectedMask >> BigInt(clauses.length) === 0n, "mask out of range");
  const rows = clauses.filter((_, i) => Boolean((selectedMask >> BigInt(i)) & 1n));
  check(rows.length === 9538, "basis size");
  for (const [i, row] of rows.entries()) {
    const p = (chunkAt(Math.floor(i / 64)) >> BigInt(36 * (i % 64))) & 0xfffffffffn;
    const recovered = [0n, 12n, 24n].map(shift => Number((p >> shift) & 4095n))
      .filter(code => code !== 0).map(code => (code % 2 === 0 ? 1 : -1) * Math.floor(code / 2));
    check(equal(row, recovered), "packed row " + i);
  }
  const units = arrayFrom(packed, "unitIndices");
  const original = frozen.split("private def unitsAt")[1].split("private def declared")[0];
  const enc = Array.from(original.matchAll(/if w\.testBit (\d+) then (\d+) else (\d+)/g));
  check(enc.length === units.length && units.length === 14, "unit table length");
  for (const [i, m] of enc.entries())
    check(Number(m[1]) === i && Number(m[2]) === 2 * units[i] && Number(m[3]) === 2 * units[i] + 1, "unit index " + i);
  const words = arrayFrom(frozen, "validWords");
  check(words.length === 990 && equal(words, admissible()), "admissible word table");
  const lengths = arrayFrom(frozen, "lengths");
  check(lengths.length === words.length, "decision table length");
  const zero = lengths.map((n, i) => n === 0 ? i : -1).filter(i => i >= 0);
  const cases = Array.from(packed.matchAll(/⟨(\d+),\s*(\d+),\s*\[([\d,]+)\]⟩/g),
    m => ({index: Number(m[1]), word: Number(m[2]), parents: m[3].split(",").map(Number)}));
  check(zero.length === 101 && equal(cases.map(s => s.index), zero), "zero-decision case set");
  let parentReferences = 0;
  let longestChain = 0;
  for (const sample of cases) {
    check(words[sample.index] === sample.word, "case word " + sample.index);
    function read(i) {
      check(Number.isInteger(i) && i >= 0 && i < rows.length + units.length, "bad parent " + i);
      if (i < rows.length) return rows[i];
      const j = i - rows.length;
      return [(sample.word >> j & 1 ? 1 : -1) * units[j]];
    }
    check(sample.parents.length > 0, "missing parent");
    let current = new Set(read(sample.parents[0]));
    for (const i of sample.parents.slice(1)) {
      const parent = read(i);
      const complements = parent.filter(lit => current.has(-lit));
      check(complements.length === 1, "pivot in case " + sample.index + ", parent " + i);
      const pivot = complements[0];
      current.delete(-pivot);
      for (const lit of parent) if (lit !== pivot) current.add(lit);
      for (const lit of current) check(!current.has(-lit), "tautological resolvent");
    }
    check(current.size === 0, "nonempty final clause, case " + sample.index);
    parentReferences += sample.parents.length;
    longestChain = Math.max(sample.parents.length, longestChain);
  }
  return {canonicalRows: clauses.length, matchedSelectedRows: rows.length, signedUnitIndices: units.length,
    admissibleWords: words.length, zeroDecisionCases: zero.length, emptyFinalClauses: cases.length,
    parentReferences, resolutionSteps: parentReferences - cases.length, maximumParentReferences: longestChain,
    caseIndices: zero};
}

console.log(JSON.stringify(verifyPacked(packedBytes.toString("utf8"), frozenBytes.toString("utf8"), encode16, admissible), null, 2));
