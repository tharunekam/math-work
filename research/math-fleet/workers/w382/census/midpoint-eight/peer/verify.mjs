import {readFileSync} from "node:fs";

function capacities15() {
  const cap = new Uint8Array(1 << 15);
  const population = new Uint8Array(cap.length);
  const progressions = [];
  for (let step = 1; 3 * step < 15; step++) {
    for (let x = 0; x + 3 * step < 15; x++) {
      progressions.push((1 << x) | (1 << (x + step)) | (1 << (x + 2 * step)) | (1 << (x + 3 * step)));
    }
  }
  const cores = [];
  for (let mask = 1; mask < cap.length; mask++) {
    population[mask] = 1 + population[mask & (mask - 1)];
    if (progressions.every(ap => (mask & ap) !== ap)) {
      cap[mask] = population[mask];
      if (mask < (1 << 12) && population[mask] === 8) cores.push(mask);
    } else {
      for (let bits = mask; bits; bits &= bits - 1) {
        const site = bits & -bits;
        cap[mask] = Math.max(cap[mask], cap[mask ^ site]);
      }
    }
  }
  return {cap, cores};
}

function progressions(length) {
  const rows = [];
  for (let step = 1; 3 * step < length; step++) {
    for (let start = 0; start + 3 * step < length; start++) {
      rows.push([start, start + step, start + 2 * step, start + 3 * step]);
    }
  }
  return rows;
}

const bit = site => 1n << BigInt(site);
const block = (1n << 15n) - 1n;
const half = (1n << 45n) - 1n;
function bounds(mask, cap) {
  const a = Number(mask & block);
  const b = Number((mask >> 15n) & block);
  const c = Number((mask >> 30n) & block);
  return {upper: cap[a] + cap[b] + cap[c],
    top: c ? 61 - Math.clz32(c) : b ? 46 - Math.clz32(b) : 31 - Math.clz32(a)};
}

/** Enumerate all left masks that can coexist with each chosen eight-site central witness. */
function leftCensus(cap, cores) {
  const fromSecond = Array.from({length: 57}, () => []);
  const rows = progressions(57).map(([x, y, z, w]) => {
    const upper = bit(z) | bit(w);
    fromSecond[y].push([bit(x), upper]);
    return [bit(x), upper | bit(y)];
  });
  const pairs = [];
  let nodes = 0;
  for (const core of cores) {
    const right = BigInt(core) << 45n;
    let available = half;
    for (const [first, three] of rows) {
      if ((right & three) === three) available &= ~first;
    }
    function visit(left, free, count) {
      nodes++;
      const {upper, top} = bounds(free, cap);
      if (count + upper < 20) return;
      if (!free) {
        pairs.push({core, left: Number(left), count});
        return;
      }
      const site = bit(top);
      const rest = free ^ site;
      const chosen = left | right;
      let allowed = rest;
      for (const [first, others] of fromSecond[top]) {
        if ((chosen & others) === others) allowed &= ~first;
      }
      visit(left | site, allowed, count + 1);
      visit(left, rest, count);
    }
    visit(0n, available, 0);
  }
  pairs.sort((a, b) => a.core - b.core || a.left - b.left);
  return {pairs, nodes};
}

/** Fix the actual entire left half and the chosen eight right sites, leaving all other right sites free. */
function rightCompletions(cap, pairs) {
  const after = Array.from({length: 90}, () => []);
  const rows = progressions(90).map(sites => {
    const mask = sites.reduce((m, s) => m | bit(s), 0n);
    for (const y of sites) if (y >= 45) {
      for (const z of sites) if (z >= 45 && y !== z) {
        after[y].push([bit(z), mask ^ bit(y) ^ bit(z)]);
      }
    }
    return {sites, mask};
  });
  let nodes = 0;
  let survivors = 0;
  for (const pair of pairs) {
    const fixed = BigInt(pair.left) | (BigInt(pair.core) << 45n);
    let available = (half << 45n) & ~fixed;
    for (const {sites, mask} of rows) {
      if ((fixed & mask) === mask) throw Error("input pair contains a progression");
      for (const site of sites) if (site >= 45) {
        const remaining = mask ^ bit(site);
        if ((remaining & fixed) === remaining) available &= ~bit(site);
      }
    }
    const before = nodes;
    function visit(chosen, free, count) {
      nodes++;
      const {upper, top} = bounds(free >> 45n, cap);
      if (count + upper < 20) return;
      if (count >= 20) { survivors++; return; }
      const y = 45 + top;
      const site = bit(y);
      const rest = free ^ site;
      let allowed = rest;
      for (const [other, required] of after[y]) {
        if ((chosen & required) === required) allowed &= ~other;
      }
      visit(chosen | site, allowed, count + 1);
      visit(chosen, rest, count);
    }
    visit(fixed, available, 8);
    pair.right_search_nodes = nodes - before;
  }
  return {nodes, survivors};
}

function verify() {
  const {cap, cores} = capacities15();
  const left = leftCensus(cap, cores);
  const right = rightCompletions(cap, left.pairs);
  return {cores, left_search_nodes: left.nodes, pairs: left.pairs,
    distinct_left: new Set(left.pairs.map(p => p.left)).size,
    right_search_nodes: right.nodes, right_completions: right.survivors};
}

const actual = verify();
const expected = JSON.parse(readFileSync(new URL("./pairs.json", import.meta.url), "utf8"));
if (JSON.stringify(actual) !== JSON.stringify(expected)) throw Error("independent finite census changed");
console.log(JSON.stringify({cores:actual.cores.length,pairs:actual.pairs.length,distinct_left:actual.distinct_left,left_nodes:actual.left_search_nodes,right_nodes:actual.right_search_nodes,right_completions:actual.right_completions}));
