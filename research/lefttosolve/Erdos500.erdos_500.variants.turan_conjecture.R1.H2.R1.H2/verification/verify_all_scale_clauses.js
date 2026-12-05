/* Independent finite verifier for the nine-label distance polynomial.
   Run: node verify_all_scale_clauses.js
   Each Boolean variable records a flip of one triple from the input graph. */
"use strict";

function subsets(n, k) {
  const result = [];
  function visit(start, prefix) {
    if (prefix.length === k) {
      result.push(prefix);
      return;
    }
    for (let i = start; i <= n - (k - prefix.length); i++) visit(i + 1, [...prefix, i]);
  }
  visit(0, []);
  return result;
}

function incidence(n) {
  const triples = subsets(n, 3);
  const index = new Map(triples.map((t, i) => [t.join(""), i]));
  const quartets = subsets(n, 4).map(q => subsets(4, 3).map(
    positions => index.get(positions.map(i => q[i]).join(""))));
  const neighbors = triples.map(() => []);
  quartets.forEach((faces, q) => faces.forEach(t => neighbors[t].push(q)));
  return {triples, index, quartets, neighbors};
}

const illegal = count => count === 1 || count === 4;
const sum = values => values.reduce((a, b) => a + b, 0);

function below(inc, original, costs, limit) {
  if (!costs.every(c => c >= 0 && Number.isSafeInteger(c)) ||
      !Number.isSafeInteger(sum(costs) + limit)) throw Error("Invalid exact-integer budget");
  const fixed = new Uint8Array(costs.length);
  const counts = inc.quartets.map(q => sum(q.map(t => original[t])));
  const edits = [];
  const stats = {nodes: 0, emptyClauses: 0, disjointBounds: 0, branches: 0, maxDepth: 0};
  let counterexample = null;

  function toggle(t, sign) {
    for (const q of inc.neighbors[t]) counts[q] += sign * (1 - 2 * original[t]);
  }

  function visit(spent) {
    stats.nodes++;
    stats.maxDepth = Math.max(stats.maxDepth, edits.length);
    if (spent >= limit) return;
    const clauses = [];
    for (let q = 0; q < counts.length; q++) {
      if (!illegal(counts[q])) continue;
      const options = inc.quartets[q].filter(t => !fixed[t] && spent + costs[t] < limit);
      if (!options.length) {
        stats.emptyClauses++;
        return;
      }
      clauses.push({options, minimum: Math.min(...options.map(t => costs[t]))});
    }
    if (!clauses.length) {
      counterexample = edits.slice();
      return;
    }

    // Every still-illegal quartet needs an additional flip. Pairwise disjoint
    // sets of affordable options charge different triples in every extension.
    clauses.sort((a, b) => b.minimum - a.minimum);
    const used = new Uint8Array(costs.length);
    let lower = spent;
    for (const {options, minimum} of clauses) {
      if (options.some(t => used[t])) continue;
      lower += minimum;
      for (const t of options) used[t] = 1;
    }
    if (lower >= limit) {
      stats.disjointBounds++;
      return;
    }

    clauses.sort((a, b) => a.options.length - b.options.length || b.minimum - a.minimum);
    const choices = clauses[0].options;
    for (const t of choices) {
      // The branch chooses the first additional flip on this quartet. Earlier
      // siblings remain fixed at their original values until the loop ends.
      fixed[t] = 1;
      toggle(t, 1);
      edits.push(t);
      stats.branches++;
      visit(spent + costs[t]);
      edits.pop();
      toggle(t, -1);
      if (counterexample !== null) break;
    }
    for (const t of choices) fixed[t] = 0;
  }

  visit(0);
  return {counterexample, stats};
}

function exhaustiveSelfTest() {
  const inc = incidence(5);
  const graphs = Array.from({length: 2 ** inc.triples.length},
    (_, m) => inc.triples.map((_, j) => (m >> j) & 1));
  const clean = graphs.filter(g => inc.quartets.every(q => !illegal(sum(q.map(t => g[t])))));
  let comparisons = 0;
  for (const costs of [Array(10).fill(1), [0, 5, 1, 0, 7, 2, 1, 4, 0, 3]]) {
    for (const g of graphs) {
      const distance = Math.min(...clean.map(h => sum(h.map((v, i) => v === g[i] ? 0 : costs[i]))));
      if (below(inc, g, costs, distance).counterexample !== null) throw Error("False positive");
      const edits = below(inc, g, costs, distance + 1).counterexample;
      if (!edits || sum(edits.map(t => costs[t])) !== distance) throw Error("False negative");
      const h = g.slice();
      edits.forEach(t => h[t] ^= 1);
      if (inc.quartets.some(q => illegal(sum(q.map(t => h[t]))))) throw Error("Invalid witness");
      comparisons += 2;
    }
  }
  return {allFiveVertexHosts: graphs.length, cleanFiveVertexGraphs: clean.length, comparisons};
}

function verifyAllScales() {
  const inc = incidence(9);
  const w = [564, 1081, 1081, 690, 237, 237, 395, 120, 288];
  const host = new Set(("012 014 015 017 018 024 025 027 028 034 035 036 047 048 057 058 " +
    "067 068 126 134 136 137 138 146 156 167 178 234 236 237 238 246 256 " +
    "267 268 278 345 348 356 357 358 468 478 568 578").split(" "));
  const original = inc.triples.map(t => Number(host.has(t.join(""))));
  const repair = ["023", "134", "234", "345", "346", "347"].map(t => inc.index.get(t));
  const target = original.slice();
  repair.forEach(t => target[t] ^= 1);
  if (sum(original) !== 45 || inc.quartets.some(q => illegal(sum(q.map(t => target[t]))))) {
    throw Error("Incorrect input graph or explicit repair");
  }
  const parameters = [[1,1,1,1], [3,2,1,0], [12,8,5,3], [4,1,0,0], [4,2,1,0]];
  return parameters.map(coefficients => {
    const costs = inc.triples.map(t => {
      const heavy = t.filter(v => v >= 4).length;
      return coefficients[3 - heavy] * t.reduce((weight, v) => weight * w[v], 1);
    });
    const limit = sum(repair.map(t => costs[t]));
    const expected = sum([0, 122974560, 353551860, 420681960].map((v, i) => v * coefficients[i]));
    if (limit !== expected) throw Error("Repair does not attain the proposed threshold");
    const {counterexample, stats} = below(inc, original, costs, limit);
    if (counterexample !== null) throw Error("A lower-cost clean graph exists: " + counterexample);
    return {coefficients, minimum: limit, ...stats};
  });
}

console.log(JSON.stringify({selfTest: exhaustiveSelfTest(), inequalities: verifyAllScales()}, null, 2));
