'use strict';

// A used point is encoded by the set of exceptional triples to which it belongs.
function bitCount(mask) {
  let n = 0;
  for (; mask; mask &= mask - 1) ++n;
  return n;
}

function minimumCoverCost(vertices, weights, edges) {
  const full = (1 << edges) - 1;
  const cost = Array(full + 1).fill(Infinity);
  cost[0] = 0;
  for (let i = 0; i < vertices.length; ++i) {
    for (let covered = full; covered >= 0; --covered) {
      const extended = covered | vertices[i];
      cost[extended] = Math.min(cost[extended], cost[covered] + weights[i]);
    }
  }
  return cost[full];
}

function canonicalKey(used, m) {
  const edges = Array.from({length: m}, (_, i) => used.filter(mask => mask & (1 << i)));
  const signatures = edges.map((edge, i) => {
    const degrees = edge.map(bitCount).sort().join('');
    const overlaps = edges.map((_, j) => i === j ? 0 :
      edge.filter(mask => mask & (1 << j)).length).sort().join('');
    return degrees + '/' + overlaps;
  });
  const sorted = signatures.slice().sort();
  let best = null;
  const rename = Array(m);
  function permute(at, taken) {
    if (at === m) {
      const image = used.map(mask => {
        let value = 0;
        for (let i = 0; i < m; ++i) if (mask & (1 << i)) value |= 1 << rename[i];
        return value;
      }).sort((a, b) => a - b);
      const key = String.fromCharCode(...image);
      if (best === null || key < best) best = key;
      return;
    }
    for (let i = 0; i < m; ++i) {
      if (signatures[i] !== sorted[at] || (taken & (1 << i))) continue;
      rename[i] = at;
      permute(at + 1, taken | (1 << i));
    }
  }
  permute(0, 0);
  return best;
}

function extend(used, m, next) {
  const vertices = used.concat(Array(16 - used.length).fill(0)).sort((a, b) => a - b);
  for (let a = 0; a < 14; ++a) {
    if (a > 0 && vertices[a] === vertices[a - 1]) continue;
    for (let b = a + 1; b < 15; ++b) {
      if (b > a + 1 && vertices[b] === vertices[b - 1]) continue;
      for (let c = b + 1; c < 16; ++c) {
        if (c > b + 1 && vertices[c] === vertices[c - 1]) continue;
        if ((vertices[a] & vertices[b] & vertices[c]) !== 0) continue;
        const child = vertices.slice();
        for (const i of [a, b, c]) child[i] |= 1 << (m - 1);
        const positive = child.filter(Boolean);
        const degrees = positive.map(bitCount).sort((x, y) => y - x);
        if (degrees[0] > 3) continue;
        if (m === 6 && degrees.slice(0, 8).reduce((x, y) => x + y, 0) < 14) continue;
        const cover = minimumCoverCost(positive, positive.map(() => 1), m);
        if (cover + 6 - m < 4) continue;
        const key = canonicalKey(positive, m);
        if (!next.has(key)) next.set(key, Array.from(key, ch => ch.charCodeAt(0)));
      }
    }
  }
}

function testWeights(used) {
  const vertices = used.concat(Array(16 - used.length).fill(0));
  let assignments = 0, passes = 0;
  const weights = Array(16);
  function visit(i, high) {
    if (high > 8 || high + 16 - i < 8) return;
    if (i === 16) {
      ++assignments;
      if (minimumCoverCost(vertices, weights, 6) >= 12) ++passes;
      return;
    }
    for (let cost = 2; cost <= 3; ++cost) {
      if (i && vertices[i] === vertices[i - 1] && cost < weights[i - 1]) continue;
      weights[i] = cost;
      visit(i + 1, high + Number(cost === 3));
    }
  }
  visit(0, 0);
  return {assignments, passes};
}

function run() {
  for (let e = 0; e <= 216; ++e) {
    for (let a = 0; a <= 91; ++a) {
      const d = Math.floor(a / 14);
      const leastForks = 14 * d * (d - 1) / 2 + (a % 14) * d;
      if (e + leastForks <= 364 && e + a > 287) throw Error('Convex bound failed');
    }
  }
  let layer = [[]];
  const stages = [];
  for (let m = 1; m <= 6; ++m) {
    const next = new Map();
    for (const type of layer) extend(type, m, next);
    layer = [...next.values()];
    stages.push(layer.length);
  }
  let assignments = 0, passes = 0;
  for (const type of layer) {
    const result = testWeights(type);
    assignments += result.assignments;
    passes += result.passes;
  }
  if (JSON.stringify(stages) !== '[1,3,12,55,124,78]' || assignments !== 75214 ||
      passes !== 0) throw Error('Unexpected cover counts');
  return {stages, assignments, passes};
}

console.log(JSON.stringify(run(), null, 2));
