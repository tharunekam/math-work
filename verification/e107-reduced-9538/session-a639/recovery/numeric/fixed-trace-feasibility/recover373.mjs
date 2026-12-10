import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { encode16, admissible } from "../../baseline/archive_base64/formula.mjs";

// Data-only diagnostic, not an activated reduction or a Lean acceptance claim.
// From this directory: node analyze.mjs [path/to/pinned/proof.lean] > /tmp/sizes.json
// Compare /tmp/sizes.json with summary.json. Optional --case10 as first argument
// prints the 2,653-byte canonical certificate only (no trailing newline).
// The watched solver and extraction below adapt numeric-replay/replay-frozen-cases.mjs
// in verification/e107-reduced-9538, pinned Git blob fd7ddc016cceb8db6117e6d7fdbd6870720df3e1.
// Original graph, candidate, formula, solver and proof credits remain with their authors.
// Pass --parents as the first argument for copy-batch/measure.mjs. The default summary is unchanged.
const sha256 = data => createHash("sha256").update(data).digest("hex");
const bytes = text => Buffer.byteLength(text, "utf8");
const sourceSha = "19b2e597fd1218a13de26c5414e6a6bebcc30d0552c229e07403411889816335";
const formulaSha = "59a135f176e1498f1d793a299c5fdc1d484b0b3516537674c8cd81388df8ec8c";
const certificateSha = "9dec2bf0b2b64cc102e6f3bfec8fe48e4b2660e7fa161f9e129b67fdeacf6d45";
const only10 = process.argv[2] === "--case10";
const parentMode = process.argv[2] === "--parents";
const file = process.argv[only10 || parentMode ? 3 : 2] ?? new URL("../../hosted/proof.lean", import.meta.url);
const source = readFileSync(file, "utf8");
const formula = readFileSync(new URL("../../baseline/archive_base64/formula.mjs", import.meta.url));
if (sha256(source) !== sourceSha || sha256(formula) !== formulaSha)
  throw Error("input mismatch; use the pinned proof and formula at faac925786c21ad2c677c98ba980833204c4a055");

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
  const events = [];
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
    const parentIds = [k];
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
      parentIds.push(id);
      references++;
      resolutionSteps++;
    }
    for (const p of live) if (!wanted.has(p)) throw Error("unjustified weakening");
    // The exact union with target is Fleet107.Clause.both. The unique opposite
    // pivot above also makes the original direction/log2 cut unambiguous.
    events.push({parents: parentIds, extra: target.filter(p => !live.has(p))});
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
        return {decisions: branch, conflicts, references, resolutionSteps, restarts, events};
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


// Validate the actual 38-bit packed source rows against the independent formula and mask.
function checkRows(text, raw) {
  let x = BigInt(text.match(/private def packed : Nat := (0x[0-9a-f]+)/)[1]);
  for (const row of raw) {
    const word = x & ((1n << 38n) - 1n);
    const fields = Number(word & 3n);
    if (fields !== row.length) throw Error("packed row length");
    for (let j = 0; j < fields; j++) {
      if (Number(word >> BigInt(2 + 12 * j) & 4095n) !== row[j]) throw Error("packed literal");
    }
    x >>= 38n;
  }
  if (x !== 0n) throw Error("packed tail");
}

// Check the decoded, renumbered packet independently of the watched solver.
// Each step has exactly one complementary pair at every cut. No weakening is needed.
function validatePacket(raw, units, events) {
  const base = raw.length + units.length;
  const learned = [];
  function read(id) {
    if (!Number.isInteger(id) || id < 0 || id >= base + learned.length)
      throw Error("nonprevious packet premise");
    return id < raw.length ? raw[id] : id < base ? [units[id - raw.length]] : learned[id - base];
  }
  for (const {parents, extra} of events) {
    if (!parents.length || extra.length) throw Error("unexpected step shape");
    const live = new Set(read(parents[0]));
    for (const id of parents.slice(1)) {
      const other = read(id);
      const pivots = other.filter(l => live.has(l ^ 1));
      if (pivots.length !== 1) throw Error("packet pivot");
      live.delete(pivots[0] ^ 1);
      for (const p of other) if (p !== pivots[0]) live.add(p);
    }
    learned.push([...live]);
  }
  if (!learned.length || learned.at(-1).length) throw Error("packet does not refute");
}

// Backward reachability preserves event order and keeps original row/unit IDs.
// Each pair of ASCII chars in [35,126] excluding backslash carries 13 little-endian
// bits: low + 91 * high. No quote, backslash, newline or non-ASCII is required.
// Per-case header: 11 bits; per-event parent count: 9; each ID: 14.
// The decoder is only a proposed untrusted producer of ordinary Fleet107.Step lists.
function pruneTrace(events, baseCount) {
  const seen = new Set([events.length - 1]), todo = [events.length - 1];
  while (todo.length) {
    const j = todo.pop();
    for (const p of events[j].parents) if (p >= baseCount) {
      const k = p - baseCount;
      if (k >= j) throw Error("forward premise");
      if (!seen.has(k)) { seen.add(k); todo.push(k); }
    }
  }
  const keep = [...seen].sort((a,b) => a-b);
  const ids = new Map(keep.map((j,k) => [baseCount + j, baseCount + k]));
  return keep.map(j => ({
    parents: events[j].parents.map(p => p < baseCount ? p : ids.get(p)), extra: events[j].extra
  }));
}

const digit91 = n => String.fromCharCode(n + 35 + (n >= 57 ? 1 : 0));
function value91(c) {
  const n = c.charCodeAt(0);
  if (n < 35 || n > 126 || n === 92) throw Error("bad91");
  return n - 35 - (n > 92 ? 1 : 0);
}

function pack91(events) {
  let buffer = 0, bits = 0, text = "";
  const emit = n => { text += digit91(n % 91) + digit91(Math.floor(n / 91)); };
  function put(n, width) {
    if (!Number.isInteger(n) || n < 0 || n >= 2 ** width) throw Error("width");
    buffer += n * 2 ** bits;
    bits += width;
    while (bits >= 13) { emit(buffer % 8192); buffer = Math.floor(buffer / 8192); bits -= 13; }
  }
  put(events.length, 11);
  for (const e of events) {
    if (e.extra.length) throw Error("extra literals");
    put(e.parents.length, 9);
    for (const p of e.parents) put(p, 14);
  }
  if (bits) emit(buffer);
  return text;
}

function unpack91(text) {
  let offset = 0, buffer = 0, bits = 0;
  function take(width) {
    while (bits < width) {
      if (offset + 2 > text.length) throw Error("end91");
      const n = value91(text[offset]) + 91 * value91(text[offset+1]);
      if (n >= 8192) throw Error("group91");
      offset += 2;
      buffer += n * 2 ** bits;
      bits += 13;
    }
    const v = buffer % 2 ** width;
    buffer = Math.floor(buffer / 2 ** width);
    bits -= width;
    return v;
  }
  const count = take(11), out = [];
  for (let i = 0; i < count; i++) {
    const n = take(9), parents = [];
    for (let j = 0; j < n; j++) parents.push(take(14));
    out.push({parents, extra: []});
  }
  if (offset !== text.length || buffer !== 0) throw Error("trailing91");
  return out;
}

function measure(events, baseCount) {
  const uleb = n => n < 128 ? 1 : n < 16384 ? 2 : n < 2097152 ? 3 : 4;
  let references = 0, maxParent = 0, maxParents = 0, extraLiterals = 0;
  let literalListStepBytes = 2, absolute = uleb(events.length), delta = absolute, previous = 0;
  for (let j = 0; j < events.length; j++) {
    const {parents, extra} = events[j];
    if (!parents.length || extra.length) throw Error("cannot use empty weakening");
    references += parents.length;
    maxParents = Math.max(maxParents, parents.length);
    extraLiterals += extra.length;
    literalListStepBytes += bytes("⟨" + parents[0] + ",[" + parents.slice(1).join(",") + "],⟨0,0⟩⟩") + (j ? 1 : 0);
    absolute += uleb(parents.length);
    delta += uleb(parents.length);
    for (const p of parents) {
      if (p >= baseCount + j) throw Error("nonprevious premise");
      maxParent = Math.max(maxParent, p);
      absolute += uleb(p);
      const d = p - previous;
      delta += uleb(d >= 0 ? 2*d : -2*d - 1);
      previous = p;
    }
  }
  return {
    events: events.length, references, maxParent, maxParents, extraLiterals, literalListStepBytes,
    fixed14HexDigits: Math.ceil((16 + 11 * events.length + 14 * references) / 4),
    absoluteUlebHexDigits: 2 * absolute, deltaUlebHexDigits: 2 * delta
  };
}

function processCase(index, raw, inputs) {
  const {word, units, choices} = inputs(index);
  const {decisions, conflicts, references, resolutionSteps, restarts, events} = replayCase(raw, units, choices);
  const base = raw.length + units.length;
  const kept = pruneTrace(events, base);
  const full = measure(events, base), pruned = measure(kept, base);
  if (decisions !== choices.length || full.events !== conflicts || full.references !== references ||
      resolutionSteps !== references - conflicts) throw Error("event count");
  const packet = pack91(kept), decoded = unpack91(packet);
  if (JSON.stringify(decoded) !== JSON.stringify(kept)) throw Error("packet roundtrip");
  validatePacket(raw, units, decoded);
  const packetBytes = bytes(packet);
  if (packetBytes !== 2 * Math.ceil((11 + 9 * pruned.events + 14 * pruned.references) / 13))
    throw Error("base91 length");
  const branchBytes = bytes('  | ' + index + ' => "' + packet + '"\n');
  const r = {index, word, decisions, conflicts, resolutionSteps, restarts, full, pruned,
    packetBytes, branchBytes, packetSha256: sha256(packet)};
  if (parentMode) return {index, word, units, parents:decoded.map(e => e.parents)};
  if (index === 10) {
    r.certificate = {
      source_sha256: sourceSha, case_index: index, word, base_rows: raw.length, units,
      learned_start: base, final_clause_index: base + kept.length - 1,
      all_weaken_zero: true, steps: decoded.map(e => e.parents)
    };
    if (sha256(JSON.stringify(r.certificate)) !== certificateSha) throw Error("case 10 identity");
  }
  return r;
}

function aggregate(reports, kind) {
  const rows = reports.map(r => r[kind]);
  const sums = ["events","references","extraLiterals","literalListStepBytes","fixed14HexDigits",
    "absoluteUlebHexDigits","deltaUlebHexDigits"];
  const peaks = ["events","references","maxParent","maxParents","literalListStepBytes","fixed14HexDigits"];
  return {
    totals: Object.fromEntries(sums.map(k => [k, rows.reduce((s,r) => s+r[k], 0)])),
    maxima: Object.fromEntries(peaks.map(k => {
      const value = Math.max(...rows.map(r => r[k]));
      return [k, {index: rows.findIndex(r => r[k] === value), value}];
    }))
  };
}

// For a cap and positive weights, the maximal prefix greedy partition minimizes
// contiguous group count: move the first split as far right as possible and induct.
// Binary search therefore gives the exact minimax cap. Cases cannot be split.
function splitAt(weights, cap) {
  const groups = [];
  let start = 0, sum = 0;
  for (let i = 0; i < weights.length; i++) {
    if (weights[i] > cap) return null;
    if (sum + weights[i] > cap) {
      groups.push([start,i,sum]);
      start = i;
      sum = 0;
    }
    sum += weights[i];
  }
  groups.push([start,weights.length,sum]);
  return groups;
}

function distribution(weights, includeRanges = false) {
  const total = weights.reduce((s,n) => s+n, 0), largest = Math.max(...weights);
  let lo = Math.max(largest, Math.ceil(total / 32)), hi = total;
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (splitAt(weights, mid).length <= 32) hi = mid;
    else lo = mid + 1;
  }
  const ranges = splitAt(weights, lo);
  if (ranges.length !== 32 || (splitAt(weights, lo - 1)?.length ?? Infinity) <= 32)
    throw Error("wrong minimax boundary");
  const equal = Array.from({length:32}, (_,k) => {
    const start = Math.floor(k * weights.length / 32), end = Math.floor((k + 1) * weights.length / 32);
    return [start,end,weights.slice(start,end).reduce((s,n) => s+n, 0)];
  });
  return {
    total, worst_case: [weights.indexOf(largest),largest], optimal_max_32: lo,
    equal_count_worst: equal.reduce((a,b) => a[2] > b[2] ? a : b),
    min_ranges_at_229270: splitAt(weights,229270)?.length ?? null,
    min_ranges_at_224000: splitAt(weights,224000)?.length ?? null,
    ...(includeRanges ? {optimal_ranges: ranges} : {})
  };
}

function sourceBudget(source) {
  function size(from, to, inclusive = false) {
    const i = source.indexOf(from), j = to ? source.indexOf(to,i) : source.length;
    if (i < 0 || j < i) throw Error("source markers");
    return bytes(source.slice(i,j + (inclusive ? to.length : 0)));
  }
  const removed = {
    choices: size("namespace OMA.E107ReachChoices","end OMA.E107ReachChoices",true),
    raw_solver: size("private abbrev RawClause","def caseDB (base"),
    obsolete_case_result: size("def caseResult (base","def code (i : Nat)"),
    hybrid_and_split: size("private def compactChainData","private def complete")
  };
  const common = bytes(source) - Object.values(removed).reduce((a,b) => a+b, 0);
  const tail = size("private def e107DispatchCase");
  return {removed, common, tail, after_tail_removal: common - tail};
}

function summarize(reports, source) {
  const case10 = reports[10], c = case10.certificate;
  const totals = key => reports.reduce((s,r) => s + r[key], 0);
  const common = sourceBudget(source);
  const report = fn => distribution(reports.map(fn));
  const base91 = distribution(reports.map(r => r.packetBytes), true);
  const branch = distribution(reports.map(r => r.branchBytes), true);
  const packetManifest = reports.map(r => [r.index,r.packetBytes,r.packetSha256]);
  return {
    status: "Data-only JavaScript analysis; no registered proof, activation, decoder theorem, or all-case Lean acceptance.",
    source: {
      commit: "faac925786c21ad2c677c98ba980833204c4a055",
      proof: "verification/e107-reduced-9538/session-b95b/hosted/proof.lean",
      proof_bytes: bytes(source), proof_sha256: sourceSha, formula_sha256: formulaSha
    },
    validation: {
      selected_rows: 9538, units_per_case: 14, cases: reports.length, decisions: totals("decisions"),
      conflicts: totals("conflicts"), resolution_steps: totals("resolutionSteps"), restarts: totals("restarts"),
      checks: "All candidate choice lists replayed, including hybrid shortcut indices. Checked packed rows against formula, unique pivots, zero extra weakening, unused-step pruning, dense renumbering, exact base91 roundtrip and final empty clauses after decoding.",
      packet_digest_definition: "SHA256(JSON.stringify([[case_index,packet_bytes,sha256_of_ascii_packet],...])) in increasing order",
      packet_digest: sha256(JSON.stringify(packetManifest))
    },
    case10: {
      word: c.word, units: c.units, first_learned: c.learned_start, final_id: c.final_clause_index,
      steps: case10.pruned.events, references: case10.pruned.references, all_weaken_zero: true,
      canonical_json_bytes: bytes(JSON.stringify(c)), canonical_json_sha256: certificateSha,
      reproduce: "node analyze.mjs --case10 > /tmp/case10.json"
    },
    full: aggregate(reports, "full"), pruned: aggregate(reports, "pruned"),
    worst_case_373: {word: reports[373].word, decisions: reports[373].decisions, restarts: reports[373].restarts,
      full: reports[373].full, pruned: reports[373].pruned, base91_bytes: reports[373].packetBytes,
      packet_sha256: reports[373].packetSha256},
    size_models: {
      range_format: "[start inclusive, end exclusive, payload bytes]. Greedy plus binary search minimizes maximum over 32 ordered contiguous ranges. Null means an individual case exceeds the cap.",
      literal: "UTF-8 bytes of [⟨first,[rest],⟨0,0⟩⟩,...] without declarations.",
      fixed14: "Hex digits only, independently padded per case: event count 16 bits, each parent count 11 bits, each ID 14 bits.",
      uleb: "Hex digits for unsigned LEB128 case count, per-event count and parent IDs. Delta variant zigzags ID differences from previous ID, initially zero per case.",
      base91: "11-bit event count; each step uses 9-bit parent count and 14-bit parent IDs. Pair of printable chars for each 13-bit little-endian group, zero-padded only at case end. Digits use ASCII 35..126 excluding backslash. Decoder is proposed, not kernel-tested.",
      branch: "Exact text for one Lean match branch per case including spaces, string delimiters and newline; excludes outer definition and default branch."
    },
    partitions: {
      full_literal: report(r => r.full.literalListStepBytes),
      pruned_literal: report(r => r.pruned.literalListStepBytes),
      full_fixed14_hex: report(r => r.full.fixed14HexDigits),
      pruned_fixed14_hex: distribution(reports.map(r => r.pruned.fixed14HexDigits),true),
      pruned_base91: base91, pruned_base91_with_branches: branch
    },
    budget: {
      file_cap: 524288, stripped_source_estimate: common,
      max_common_before_wrappers: 524288 - base91.optimal_max_32,
      remaining_after_estimated_common: 524288 - common.after_tail_removal - base91.optimal_max_32,
      remaining_with_match_branches: 524288 - common.after_tail_removal - branch.optimal_max_32,
      caveat: "Source subtraction is a sizing model, not a compiling refactor. It must restore maskClause/varId and replace complete, trace decoder, dispatch and range theorem. It proves neither a 512KiB final fit nor kernel performance. Any new range registration requires owner coordination."
    }
  };
}

const {raw, inputs} = makeInputs(source, encode16, admissible);
checkRows(source, raw);

import { packLZ, unpackLZ } from "../copy-batch/lz.mjs";
import { writeFileSync } from "node:fs";
import { strict as assert } from "node:assert";
assert(parentMode,"pass --parents hosted/pinned.lean");
const tested = 373;
const r = processCase(tested, raw, inputs);
assert.equal(r.parents.length,1499);
const before = replayCase(raw,r.units,inputs(tested).choices);
const packet = packLZ(r.parents);
const plain = unpackLZ(packet);
assert.deepStrictEqual(plain,r.parents);
validatePacket(raw,r.units,plain.map(parents => ({parents,extra:[]})));
const chunks=packet.match(/.{1,32}/g);
assert.equal(chunks.join(''),packet);
const current=readFileSync("hosted/proof.lean","utf8");
const currentInputs=makeInputs(current,encode16,admissible);
assert.deepStrictEqual(currentInputs.raw,raw);
assert.deepStrictEqual(currentInputs.inputs(tested),inputs(tested));
checkRows(current,raw);
const oracle=processCase(tested,currentInputs.raw,currentInputs.inputs);
assert.deepStrictEqual(oracle,r);
const counts={index:r.index,word:r.word,units:r.units,raw_rows:raw.length,base:raw.length+r.units.length,
  choices:inputs(tested).choices.length,unpruned_events:before.events.length,unpruned_references:before.references,
  pruned_events:r.parents.length,pruned_references:r.parents.flat().length,max_id:Math.max(...r.parents.flat()),max_row:Math.max(...r.parents.map(t=>t.length)),
  payload_bytes:packet.length,chunk_count:chunks.length,tail_bytes:chunks.at(-1).length,packet_sha256:sha256(packet),pinned_source_sha256:sourceSha,current_source_sha256:sha256(current),formula_sha256:formulaSha};
for (const [file,value] of Object.entries({"case373.json":JSON.stringify({...r,packet}),"pruned373.json":JSON.stringify(r),"packet373.txt":packet,"chunks373.json":JSON.stringify(chunks),"base373.json":JSON.stringify(raw),"stats373.json":JSON.stringify(counts,null,2)+"\n"}))writeFileSync(file,value);
console.log(JSON.stringify(counts));
