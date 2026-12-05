// Run with node acyclic_q6_insertion.js. Coordinates are numbered from bit zero.
"use strict";

const dimension = 6, shoreSize = 32;
const bit = i => (1 << i) >>> 0;
const first = x => 31 - Math.clz32(x & -x);
function popcount(x) {
  let count = 0;
  for (x >>>= 0; x; x = (x & (x - 1)) >>> 0) count++;
  return count;
}
function requireTrue(condition, reason) {
  if (!condition) throw Error(reason);
}

// Removing the most significant coordinate labels either parity shore bijectively.
function vertex(i, parity) { return i | ((parity ^ (popcount(i) % 2)) << 5); }

function solveOrder(projected) {
  requireTrue(projected.length === 32 && new Set(projected).size === 32 &&
    projected.every(x => Number.isInteger(x) && x >= 0 && x < 32), "odd permutation");
  const odds = projected.map(x => vertex(x, 1));
  const rank = new Uint8Array(64);
  odds.forEach((v, i) => { rank[v] = i; });
  const rows = odds.map((v, t) => {
    const neighbors = Array.from({length: dimension}, (_, i) => (v ^ bit(i)) & 31);
    const disallowed = [];
    for (let i = 0; i < dimension; i++) for (let j = 0; j < i; j++) {
      if (rank[v ^ bit(i) ^ bit(j)] > t)
        disallowed.push((bit(neighbors[i]) | bit(neighbors[j])) >>> 0);
    }
    const legal = [];
    for (let axes = 0; axes < 64; axes++) {
      let mask = 0;
      for (let i = 0; i < dimension; i++)
        if (axes & bit(i)) mask = (mask | bit(neighbors[i])) >>> 0;
      if (disallowed.every(pair => ((pair & mask) >>> 0) !== pair))
        legal.push({mask, degree: popcount(mask)});
    }
    legal.sort((a, b) => b.degree - a.degree || a.mask - b.mask);
    return {
      neighbors: neighbors.reduce((a, i) => (a | bit(i)) >>> 0, 0),
      legal, cap: legal[0].degree
    };
  });
  let future = 0;
  for (let t = shoreSize - 1; t >= 0; t--) {
    future = (future | rows[t].neighbors) >>> 0;
    rows[t].future = future;
  }
  const ideal = rows.reduce((a, r) => a + r.cap, 0), attempts = [];
  for (let budget = 0; budget <= ideal; budget++) {
    const failed = Array.from({length: shoreSize}, () => new Map()), choice = [];
    let nodes = 0;
    function visit(t, active, remaining) {
      if (t === shoreSize) return true;
      const row = rows[t], live = (active & row.future) >>> 0;
      const previous = failed[t].get(live);
      if (previous !== undefined && previous >= remaining) return false;
      nodes++;
      const forced = (live & row.neighbors) >>> 0;
      for (const candidate of row.legal) {
        const cost = row.cap - candidate.degree;
        if (cost > remaining) break;
        if (((candidate.mask & forced) >>> 0) !== forced) continue;
        const after = (live | candidate.mask) >>> 0;
        let futureCost = 0;
        for (let j = t + 1; j < shoreSize; j++) {
          const r = rows[j], required = (after & r.neighbors) >>> 0;
          if (!required) continue;
          const best = r.legal.find(c => ((c.mask & required) >>> 0) === required);
          if (!best) { futureCost = remaining + 1; break; }
          futureCost += r.cap - best.degree;
          if (futureCost > remaining - cost) break;
        }
        if (futureCost > remaining - cost) continue;
        if (visit(t + 1, after, remaining - cost)) {
          choice[t] = candidate.mask;
          return true;
        }
      }
      failed[t].set(live, remaining);
      return false;
    }
    const feasible = visit(0, 0, budget);
    attempts.push({budget, nodes, feasible});
    if (!feasible) continue;
    let used = 0;
    const order = [];
    for (let t = 0; t < shoreSize; t++) {
      for (let m = (choice[t] & ~used) >>> 0; m; m = (m & (m - 1)) >>> 0)
        order.push(vertex(first(m), 0));
      used = (used | choice[t]) >>> 0;
      order.push(odds[t]);
    }
    for (let i = 0; i < shoreSize; i++) if (!(used & bit(i))) order.push(vertex(i, 0));
    return {oddLowBits: projected, cliqueUpper: ideal, maximum: ideal - budget, attempts, order};
  }
  throw Error("empty retained graph should be admissible");
}

// Reconstruct the retained graph from a full order, and check the cube directly.
function verify(proof) {
  const order = proof.order, rank = new Int16Array(64).fill(-1);
  requireTrue(order.length === 64, "order length");
  order.forEach((v, t) => {
    requireTrue(Number.isInteger(v) && v >= 0 && v < 64 && rank[v] === -1, "order");
    rank[v] = t;
  });
  const directionCounts = Array(6).fill(0), degrees = Array(64).fill(0);
  const outgoing = Array.from({length: 64}, () => []), indegree = Array(64).fill(0);
  const facesBySize = Array(5).fill(0);
  const edgeId = (v, i) => 32*i + (v & (bit(i)-1)) + ((v >> (i+1)) << i);
  let mask = 0n;
  for (let v = 0; v < 64; v++) for (let i = 0; i < 6; i++) {
    if (v & bit(i)) continue;
    const w = v ^ bit(i), odd = popcount(v) % 2 === 1;
    const kept = (rank[v] < rank[w]) !== odd;
    if (kept) {
      directionCounts[i]++; degrees[v]++; degrees[w]++;
      mask |= 1n << BigInt(edgeId(v, i));
    }
    const from = kept !== odd ? v : w, to = from === v ? w : v;
    outgoing[from].push(to); indegree[to]++;
  }
  const queue = [];
  for (let v = 0; v < 64; v++) if (!indegree[v]) queue.push(v);
  for (let t = 0; t < queue.length; t++)
    for (const w of outgoing[queue[t]]) if (--indegree[w] === 0) queue.push(w);
  requireTrue(queue.length === 64, "directed cycle");
  for (let v = 0; v < 64; v++) for (let i = 0; i < 6; i++) for (let j = 0; j < i; j++) {
    if (v & (bit(i) | bit(j))) continue;
    const edges = [edgeId(v, i), edgeId(v, j), edgeId(v ^ bit(j), i), edgeId(v ^ bit(i), j)];
    const kept = edges.reduce((s, e) => s + Number(mask >> BigInt(e) & 1n), 0);
    facesBySize[kept]++;
  }
  requireTrue(directionCounts.reduce((a, b) => a+b, 0) === proof.maximum, "edge sum");
  requireTrue(facesBySize[4] === 0 && facesBySize.reduce((a,b) => a+b, 0) === 240, "faces");
  const degreeHistogram = Array(7).fill(0);
  degrees.forEach(d => { degreeHistogram[d]++; });
  return {mask: mask.toString(16), directionCounts, degreeHistogram, facesBySize};
}

const sampleOrders = [[2,8,24,14,9,25,4,17,16,28,13,11,27,19,1,5,0,3,12,21,7,22,10,29,18,26,15,6,31,30,20,23],[4,1,20,21,3,16,17,19,2,28,7,13,11,29,9,25,5,0,23,6,24,22,31,8,10,18,26,27,30,12,15,14],[16,4,21,1,13,17,20,3,19,28,2,7,29,22,11,9,5,0,6,25,27,31,24,18,23,8,26,30,10,14,12,15]];
const checks = sampleOrders.map(odd => {
  const result = solveOrder(odd);
  return {...result, ...verify(result)};
});
console.log(JSON.stringify(checks, null, 2));
