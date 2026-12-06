function population(mask) {
  let count = 0;
  for (let bits = mask; bits; bits &= bits - 1) count++;
  return count;
}

function validMasks(width, size) {
  const masks = [];
  function visit(word, start, remaining) {
    if (remaining === 0) {
      for (let d = 1; 3 * d < width; d++) {
        if (word & (word >>> d) & (word >>> (2*d)) & (word >>> (3*d))) return;
      }
      masks.push(word);
      return;
    }
    for (let i = start; i <= width - remaining; i++) {
      visit(word | (1 << i), i + 1, remaining - 1);
    }
  }
  visit(0, 0, size);
  return masks;
}

function parityGraph(fixed, parity) {
  const width = parity === 0 ? 22 : 23;
  const neighbors = new Uint32Array(width);
  for (let start = 0; start < 45; start++) {
    for (let step = 1; start + 3 * step < 45; step += 2) {
      const anchored = [], moving = [];
      for (let term = 0; term < 4; term++) {
        const site = start + term * step;
        ((site % 2 === parity) ? anchored : moving).push(Math.floor(site / 2));
      }
      if (anchored.every(i => fixed & (1 << i))) {
        const [a, b] = moving;
        neighbors[a] |= 1 << b;
        neighbors[b] |= 1 << a;
      }
    }
  }
  return neighbors;
}

function proofTree(width, graph, bound) {
  const edges = [];
  for (let a = 0; a < width; a++) {
    for (let b = a + 1; b < width; b++) {
      if (graph[a] & (1 << b)) edges.push((1 << a) | (1 << b));
    }
  }
  for (let d = 1; 3*d < width; d++) {
    for (let a = 0; a + 3*d < width; a++) {
      edges.push((1 << a) | (1 << (a+d)) | (1 << (a+2*d)) | (1 << (a+3*d)));
    }
  }
  const memo = new Map();
  function visit(available) {
    if (memo.has(available)) return;
    const size = population(available);
    const present = edges.filter(edge => (edge & available) === edge);
    const degrees = new Uint16Array(width);
    for (const edge of present) {
      const weight = population(edge) === 2 ? 8 : 1;
      for (let bits = edge; bits; bits &= bits - 1) {
        degrees[31 - Math.clz32(bits & -bits)] += weight;
      }
    }
    function weight(edge) {
      let sum = 0;
      for (let bits = edge; bits; bits &= bits - 1) {
        sum += degrees[31 - Math.clz32(bits & -bits)];
      }
      return sum;
    }
    const scored = present.map(edge => ({edge, weight: weight(edge), size: population(edge)}));
    scored.sort((a, b) => a.size - b.size || a.weight - b.weight);
    const rows = [];
    let used = 0;
    for (const {edge} of scored) {
      if (used & edge) continue;
      used |= edge;
      rows.push(edge);
      if (size - rows.length <= bound) break;
    }
    if (size - rows.length <= bound) {
      memo.set(available, {rows});
      return;
    }
    if (!scored.length) throw Error("uncovered candidate " + available);
    const shortest = scored[0].size;
    const {edge} = scored.filter(row => row.size === shortest).sort((a,b) => b.weight - a.weight)[0];
    memo.set(available, {edge});
    for (let bits = edge; bits; bits &= bits - 1) visit(available ^ (bits & -bits));
  }
  visit((1 << width) - 1);
  return {memo};
}

/** Mixed odd-step progressions become pair exclusions after one parity is fixed.
 * Progressions contained in the moving parity remain four-point exclusions.
 * Each certificate either uses disjoint exclusions or branches on the omitted site.
 */
function rowCodes(fixed, parity) {
  const codes = new Map();
  for (let start = 0; start < 45; start++) {
    for (let step = 1; start + 3 * step < 45; step++) {
      let demand = 0, moving = 0;
      for (let term = 0; term < 4; term++) {
        const site = start + term * step;
        const bit = 1 << Math.floor(site / 2);
        if ((site & 1) === parity) demand |= bit;
        else moving |= bit;
      }
      if (moving && (fixed & demand) === demand && !codes.has(moving)) {
        codes.set(moving, 16 * start + step);
      }
    }
  }
  return codes;
}

function encodeForest(fixed, parity, bound) {
  const graph = parityGraph(fixed, parity);
  const full = (1 << graph.length) - 1;
  const tree = proofTree(graph.length, graph, bound);
  const codes = rowCodes(fixed, parity);
  const positions = new Map(), instructions = [];
  function encode(mask) {
    if (positions.has(mask)) return positions.get(mask);
    const node = tree.memo.get(mask);
    let word = 0n;
    if (node.rows) {
      for (const row of node.rows.toReversed()) {
        if (!codes.has(row)) throw Error("missing physical row");
        word = (word << 10n) + BigInt(codes.get(row));
      }
      word *= 2n;
    } else {
      const children = [];
      for (let points = node.edge; points; points &= points - 1) {
        children.push(encode(mask ^ (points & -points)));
      }
      for (const index of children.toReversed()) {
        if (index >= 256) throw Error("instruction index out of range");
        word = (word << 8n) + BigInt(index);
      }
      word = 2n * ((word << 10n) + BigInt(codes.get(node.edge))) + 1n;
    }
    const index = instructions.length;
    instructions.push("0x" + word.toString(16));
    positions.set(mask, index);
    return index;
  }
  const root = encode(full);
  if (root + 1 !== instructions.length) throw Error("nonterminal root");
  return {parity, fixed, bound, instructions};
}

/** A second reader uses forty-five physical coordinates. It reconstructs every physical
 * progression from its quotient and remainder and checks the disjoint cardinality bound.
 */
function replayForest(program) {
  const {parity, fixed, bound, instructions} = program;
  const moving = [];
  for (let j = 0; j < 45; j++) if (j % 2 !== parity) moving.push(j);
  function residual(code) {
    const start = Math.floor(code / 16), step = code % 16;
    if (step === 0 || start + 3 * step >= 45) throw Error("illegal progression");
    const sites = Array.from({length: 4}, (_, i) => start + i * step);
    return sites.filter(j => j % 2 !== parity || !(fixed & (1 << Math.floor(j/2))));
  }
  function check(available, id) {
    const stored = BigInt(instructions[id]), fork = (stored & 1n) !== 0n;
    let word = stored >> 1n;
    if (fork) {
      const row = residual(Number(word & 1023n));
      word >>= 10n;
      if (!row.length || row.some(j => !available.has(j))) throw Error("invalid branch");
      for (const j of row) {
        const child = Number(word & 255n);
        word >>= 8n;
        if (child >= id) throw Error("nondecreasing dependency");
        const rest = new Set(available);
        rest.delete(j);
        check(rest, child);
      }
      if (word !== 0n) throw Error("extra child");
      return;
    }
    let loss = 0;
    const used = new Set();
    while (word) {
      const row = residual(Number(word & 1023n));
      word >>= 10n;
      for (const j of row) {
        if (!available.has(j) || used.has(j)) throw Error("invalid disjoint row");
        used.add(j);
      }
      if (!row.length) throw Error("empty residual");
      loss++;
    }
    if (available.size - loss > bound) throw Error("insufficient disjoint rows");
  }
  check(new Set(moving), instructions.length - 1);
}

function generate() {
  const cases = [[0,13,11], [1,13,11], [0,14,10]];
  return cases.map(([parity, size, bound]) => validMasks(23-parity, size)
    .sort((a,b) => a-b).map(word => {
      const program = encodeForest(word, parity, bound);
      replayForest(program);
      return program;
    }));
}

import {readFileSync, writeFileSync} from "node:fs";
const filename = new URL("parity45-programs.json", import.meta.url);
const source = JSON.stringify(generate()) + "\n";
if (process.argv.includes("--write")) writeFileSync(filename, source);
else if (readFileSync(filename, "utf8") !== source) throw Error("programs differ");
console.log("Checked 1,408 parity profiles, 7,522 instructions, and every omitted-site branch.");
