import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { encode16, admissible } from "../global-obstruction/formula.mjs";

// Usage from a math-work clone with the frozen blob available:
// node path/to/replay-frozen-cases.mjs [inclusive_start [exclusive_end [frozen_V6_file]]]
const frozenSha = "c9d12311698561220a7a5b603fd4a07b77350d93";
const formulaSha = "386323fa3458c8446a0c18aab5e9120db7e35787";
function gitSha(bytes) {
  return createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
}
const frozen = process.argv[4] ? readFileSync(process.argv[4]) : execFileSync("git", ["cat-file","blob",frozenSha]);
const formula = readFileSync(new URL("../global-obstruction/formula.mjs", import.meta.url));
if (gitSha(frozen) !== frozenSha || gitSha(formula) !== formulaSha) throw Error("unbound input");
const startIndex = Number(process.argv[2] ?? 0), endIndex = Number(process.argv[3] ?? 990);
if (!Number.isInteger(startIndex) || !Number.isInteger(endIndex) || startIndex < 0 || startIndex >= endIndex || endIndex > 990) throw Error("invalid half-open range");

function makeInputs(frozen, encode16, admissible) {
  const getArray = (name, parse = Number) =>
    frozen.match(new RegExp("def " + name + " : Array Nat := #\\[([^\\]]*)\\]"))[1].split(",").map(x => parse(x.trim()));
  const lengths = getArray("lengths"), packed = getArray("words", BigInt);
  const first = getArray("first"), after = getArray("after"), symbols = getArray("symbols"), offsets = getArray("offset");
  const words = getArray("validWords");
  if (words.join(",") !== admissible().join(",") || words.length !== 990 || lengths.length !== 990 || packed.length !== 990)
    throw Error("frozen word/decision domain");
  const unitText = frozen.split("private def unitsAt")[1].split("private def declared")[0];
  const unitPairs = Array.from(unitText.matchAll(/if w\.testBit (\d+) then (\d+) else (\d+)/g),
    m => [Number(m[1]), Number(m[2]), Number(m[3])]);
  if (unitPairs.length !== 14) throw Error("unit count");
  const {clauses} = encode16();
  const mask = BigInt(frozen.match(/def selectedMask : Nat := (0x[0-9a-f]+)/)[1]);
  const raw = clauses.filter((_, i) => Boolean(mask >> BigInt(i) & 1n))
    .map(row => row.map(l => 2 * Math.abs(l) + (l < 0 ? 1 : 0)));
  if (raw.length !== 9538) throw Error("selected row count");
  function inputs(k) {
    const units = unitPairs.map(([bit, yes, no]) => words[k] >> bit & 1 ? yes : no);
    let x = packed[k];
    const choices = [];
    for (let i = 0; i < lengths[k]; i++) {
      let code = 0, found = false;
      for (let len = 1; len <= 17; len++) {
        code = 2 * code + Number(x & 1n);
        x >>= 1n;
        if (first[len] <= code && code < after[len]) {
          choices.push(symbols[offsets[len] + code - first[len]]);
          found = true;
          break;
        }
      }
      if (!found) throw Error("Huffman decode failure " + k + "/" + i);
    }
    return {word: words[k], units, choices};
  }
  return {raw, inputs};
}

function replayCase(raw, units, choices) {
  const clauses = raw.map(c => c.slice());
  const db = raw.slice();
  const watches = Array.from({length: 3852}, () => []);
  const value = new Uint16Array(1926), level = new Uint16Array(1926), why = new Uint32Array(1926);
  const trail = [], bounds = [];
  let head = 0, branch = 0, conflicts = 0, references = 0, resolutionSteps = 0;
  let sinceRestart = 0, restartAt = 72, restarts = 0;
  function assign(lit, reason) {
    const v = lit >> 1;
    if (value[v]) return;
    value[v] = lit;
    level[v] = bounds.length;
    why[v] = reason;
    trail.push(lit);
  }
  function attach(i) {
    if (clauses[i].length >= 2) {
      watches[clauses[i][0]].push(i);
      watches[clauses[i][1]].push(i);
    }
  }
  for (let i = 0; i < raw.length; i++) {
    if (raw[i].length === 1) assign(raw[i][0], i + 1);
    attach(i);
  }
  for (const l of units) {
    const entry = [l];
    db.push(entry);
    clauses.push(entry);
    assign(l, clauses.length);
  }
  function propagate() {
    for (let step = 0; step < value.length && head < trail.length; step++) {
      const bad = trail[head++] ^ 1;
      const visit = watches[bad], kept = [];
      for (let j = 0; j < visit.length; j++) {
        const k = visit[j], c = clauses[k];
        if (c[0] === bad) [c[0], c[1]] = [c[1], c[0]];
        const a = c[0];
        if (value[a >> 1] === a) { kept.push(k); continue; }
        let shifted = false;
        for (let q = 2; q < c.length; q++) {
          const x = c[q];
          if (value[x >> 1] !== (x ^ 1)) {
            c[q] = bad;
            c[1] = x;
            watches[x].push(k);
            shifted = true;
            break;
          }
        }
        if (shifted) continue;
        kept.push(k);
        if (value[a >> 1] === (a ^ 1)) {
          watches[bad] = kept.concat(visit.slice(j + 1));
          return k;
        }
        assign(a, k + 1);
      }
      watches[bad] = kept;
    }
    return -1;
  }
  function analyze(k) {
    const seen = new Set();
    let nTop = 0, cursor = trail.length, u = 0;
    const ls = [0];
    for (let iter = 0; iter <= trail.length; iter++) {
      for (const l of clauses[k]) {
        const v = l >> 1;
        if (v !== (u >> 1) && !seen.has(v) && level[v]) {
          seen.add(v);
          if (level[v] === bounds.length) nTop++;
          else ls.push(l);
        }
      }
      while (cursor > 0) {
        u = trail[--cursor];
        if (seen.has(u >> 1)) break;
      }
      if (!seen.delete(u >> 1) || nTop === 0) throw Error("analysis invariant");
      nTop--;
      if (nTop === 0) break;
      k = why[u >> 1] - 1;
      if (k < 0) throw Error("missing reason in analysis");
    }
    ls[0] = u ^ 1;
    let jump = 0, pivot = 1;
    for (let i = 1; i < ls.length; i++) {
      const lev = level[ls[i] >> 1];
      if (jump < lev) { jump = lev; pivot = i; }
    }
    if (pivot > 1) [ls[1], ls[pivot]] = [ls[pivot], ls[1]];
    return [ls, jump];
  }
  function back(to) {
    if (bounds.length <= to) return;
    const cut = bounds[to];
    for (let i = cut; i < trail.length; i++) {
      const v = trail[i] >> 1;
      value[v] = level[v] = why[v] = 0;
    }
    trail.length = cut;
    bounds.length = to;
    head = cut;
  }
  function explainAndVerify(k, target) {
    const wanted = new Set(target);
    const live = new Set(db[k]);
    references++;
    for (let j = trail.length - 1; j >= 0; j--) {
      const l = trail[j], bad = l ^ 1;
      if (wanted.has(bad) || !live.has(bad)) continue;
      const id = why[l >> 1] - 1;
      if (id < 0 || id >= db.length) throw Error("missing premise");
      const parent = db[id];
      let count = 0;
      for (const p of parent) if (live.has(p ^ 1)) {
        if (p !== l) throw Error("extra resolution pivot");
        count++;
      }
      if (count !== 1) throw Error("missing resolution pivot");
      live.delete(bad);
      for (const p of parent) if (p !== l) live.add(p);
      references++;
      resolutionSteps++;
    }
    for (const p of live) if (!wanted.has(p)) throw Error("unjustified weakening");
    // The exact union with target is Fleet107.Clause.both. The unique opposite
    // pivot above also makes the original direction/log2 cut unambiguous.
    db.push(target.slice());
  }
  for (let t = 0; t < choices.length + 4096; t++) {
    const k = propagate();
    if (k >= 0) {
      conflicts++;
      if (!bounds.length) {
        explainAndVerify(k, []);
        if (db[db.length - 1].length !== 0 || branch !== choices.length)
          throw Error("final clause or unused decisions");
        return {decisions: branch, conflicts, references, resolutionSteps, restarts};
      }
      const [learned, jump] = analyze(k);
      explainAndVerify(k, learned);
      back(jump);
      const id = clauses.length;
      clauses.push(learned);
      attach(id);
      assign(learned[0], id + 1);
      if (++sinceRestart >= restartAt) {
        back(0);
        restarts++;
        const low = ((restarts ^ (restarts - 1)) >> 1) + 1;
        restartAt = 64 + 32 * low;
        sinceRestart = 0;
      }
    } else {
      if (branch === choices.length) throw Error("search ended before final conflict");
      const l = choices[branch++];
      if (l < 2 || l > 3851 || value[l >> 1]) throw Error("invalid decision " + branch);
      bounds.push(trail.length);
      assign(l, 0);
    }
  }
  throw Error("search fuel exhausted");
}

function summarize(cases, start, end) {
  const fields = ["index","word","decisions","conflicts","references","resolutionSteps","restarts"];
  const totals = Object.fromEntries(fields.slice(2).map(k => [k, cases.reduce((s,c) => s+c[k],0)]));
  return {
    kind: "Independent JavaScript replay of frozen watched-literal search and resolution; no Lean kernel or stock-checker verdict",
    candidateGitBlob: "c9d12311698561220a7a5b603fd4a07b77350d93",
    formulaGitBlob: "386323fa3458c8446a0c18aab5e9120db7e35787",
    interval: [start,end], finalEmptyClauses: cases.length, selectedRows: 9538, totals,
    columns: fields, cases: cases.map(c => fields.map(k => c[k]))};
}

const {raw, inputs} = makeInputs(frozen.toString("utf8"), encode16, admissible);
const reports = [];
for (let i = startIndex; i < endIndex; i++) {
  const {word, units, choices} = inputs(i);
  reports.push({index: i, word, ...replayCase(raw, units, choices)});
}
console.log(JSON.stringify(summarize(reports, startIndex, endIndex)));
