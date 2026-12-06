import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {homogeneousTwo} from "../refined-246/verify246.mjs";
import {homogeneousMarkersMany} from "./homogeneous-markers-many.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const triangle = n => n * (n - 1) / 2;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");
const target = 464;

function harriesGraph() {
  // Harries (3,10)-cage. The 14 chord differences repeat five times.
  const chords = [-35, -27, 27, -23, 15, -15, -9, -35, 23, -27, 27, 9, 15, -15];
  const n = 70;
  const adj = Array.from({length: n}, (_, i) => [
    (i + n - 1) % n, (i + 1) % n, (i + n + chords[i % chords.length]) % n,
  ]);
  const edgeId = adj.map(() => new Map());
  let edges = 0;
  for (let u = 0; u < n; u++) {
    assert.equal(new Set(adj[u]).size, 3);
    for (const v of adj[u]) {
      assert.ok(v !== u && adj[v].includes(u));
      assert.notEqual(u % 2, v % 2);
      if (u < v) {
        edgeId[u].set(v, edges);
        edgeId[v].set(u, edges++);
      }
    }
  }
  assert.equal(edges, 105);

  let girth = Infinity;
  for (let start = 0; start < n; start++) {
    const queue = [start];
    const distance = Array(n).fill(-1);
    const parent = Array(n).fill(-1);
    distance[start] = 0;
    for (let i = 0; i < queue.length; i++) {
      const u = queue[i];
      for (const v of adj[u]) {
        if (distance[v] === -1) {
          distance[v] = distance[u] + 1;
          parent[v] = u;
          queue.push(v);
        } else if (parent[u] !== v && parent[v] !== u) {
          girth = Math.min(girth, distance[u] + distance[v] + 1);
        }
      }
    }
    assert.equal(queue.length, n);
  }
  assert.equal(girth, 10);
  return {adj, edgeId, edges, girth};
}

function countTenCycles({adj, edgeId}) {
  const cycles = [];
  const seen = new Uint8Array(adj.length);
  for (let start = 0; start < adj.length; start++) {
    seen[start] = 1;
    function visit(u, first, depth, mask) {
      if (depth === 9) {
        // The start is the minimum vertex and the first neighbor fixes orientation.
        if (first < u && edgeId[u].has(start)) {
          cycles.push(mask | (1n << BigInt(edgeId[u].get(start))));
        }
        return;
      }
      for (const v of adj[u]) {
        if (v <= start || seen[v]) continue;
        seen[v] = 1;
        visit(v, depth === 0 ? v : first, depth + 1, mask | (1n << BigInt(edgeId[u].get(v))));
        seen[v] = 0;
      }
    }
    visit(start, -1, 0, 0n);
    seen[start] = 0;
  }
  assert.equal(cycles.length, new Set(cycles).size);
  assert.equal(cycles.length, 264);
  return cycles;
}

function atMostEdges(mask, bound) {
  let remaining = bound;
  while (mask !== 0n && remaining >= 0) {
    mask &= mask - 1n;
    remaining--;
  }
  return remaining >= 0;
}

// Every edge occurs either zero or four times in the seven nonzero words
// of a binary 3-space. On at most 19 edges, at least four words must be
// ten-cycles. Four nonzero words then include three independent ones.
function auditSparsity(host) {
  const cycles = countTenCycles(host);
  let overlappingPairs = 0;
  let independentTriples = 0;
  for (let i = 0; i < cycles.length; i++) {
    for (let j = i + 1; j < cycles.length; j++) {
      const union = cycles[i] | cycles[j];
      if (!atMostEdges(union, 19)) continue;
      overlappingPairs++;
      for (let k = j + 1; k < cycles.length; k++) {
        if ((cycles[i] ^ cycles[j]) === cycles[k]) continue;
        independentTriples++;
        assert.ok(!atMostEdges(union | cycles[k], 19));
      }
    }
  }
  return {tenCycles: cycles.length, overlappingPairs, independentTriples};
}

// Keep explicit vertex sets. Their incident graph edges become anchors.
// Extra anchors can be isolated and any of the listed monochrome triangles
// can retain its original three distinct edge colors.
function starRequirements({adj, edgeId}) {
  const n = adj.length;
  const need = Array(n + 1).fill(Infinity);
  const witness = Array(n + 1);
  for (let start = 0; start < n; start++) {
    for (const step of [1, -1]) {
      const used = new Set();
      let occupied = 0;
      for (let t = 0; t <= n; t++) {
        if (occupied < need[t]) {
          need[t] = occupied;
          witness[t] = [...used];
        }
        if (t === n) break;
        let best = -1;
        let bestNeighbors = -1;
        for (let i = 0; i < n; i++) {
          const v = (start + n + step * i) % n;
          if (used.has(v)) continue;
          const neighbors = adj[v].filter(u => used.has(u)).length;
          if (neighbors > bestNeighbors) {
            best = v;
            bestNeighbors = neighbors;
          }
        }
        used.add(best);
        occupied += 3 - bestNeighbors;
      }
    }
  }
  for (let t = 0; t <= n; t++) {
    const selected = witness[t];
    assert.equal(new Set(selected).size, t);
    const anchors = new Set(selected.flatMap(v => [...edgeId[v].values()]));
    assert.equal(anchors.size, need[t]);
    // In a simple cubic graph, distinct stars share at most one graph edge.
    const usedAnchorPairs = new Set();
    for (const v of selected) {
      const star = [...edgeId[v].values()].sort((a, b) => a - b);
      for (let a = 0; a < 3; a++) for (let b = a + 1; b < 3; b++) {
        const key = star[a] + "," + star[b];
        assert.ok(!usedAnchorPairs.has(key));
        usedAnchorPairs.add(key);
      }
    }
    assert.equal(usedAnchorPairs.size, 3 * t);
  }
  return need;
}

function capacity(need, maximum) {
  const cap = Array(maximum + 1).fill(0);
  const take = Array(maximum + 1).fill(0);
  for (let n = 0; n <= maximum; n++) {
    for (let t = 1; t < need.length; t++) {
      if (need[t] > n) continue;
      const cells = t + cap[n - need[t]];
      if (cells > cap[n]) {
        cap[n] = cells;
        take[n] = t;
      }
    }
    let left = n;
    let reconstructed = 0;
    while (take[left] > 0) {
      const t = take[left];
      reconstructed += t;
      left -= need[t];
    }
    assert.equal(reconstructed, cap[n]);
    assert.ok(left >= 0);
  }
  return cap;
}

function requiredTotals(cap, base) {
  for (let n = base; n < 2 * base; n++) assert.ok(2 * cap[n - 4] >= n + 4);
  const cutoff = 2 + triangle(base - 1) - 5;
  const attainable = new Uint8Array(cutoff + 1);
  for (let n = 4; n <= base + 3; n++) {
    for (const correction of [0, 5]) {
      for (let e = 0; e <= cap[n - 4]; e++) {
        const colors = 2 + triangle(n) - correction - 2 * e;
        if (colors > 0 && colors <= cutoff) attainable[colors] = 1;
      }
    }
  }
  const missing = [];
  for (let c = target + 1; c <= cutoff; c++) if (!attainable[c]) missing.push(c);
  return {cutoff, missing};
}

export function verify464() {
  const host = harriesGraph();
  const sparsity = auditSparsity(host);
  const need = starRequirements(host);
  const base = 72;
  const cap = capacity(need, 2 * base - 1);
  const {cutoff, missing} = requiredTotals(cap, base);
  const first = homogeneousTwo(target, missing);
  const [second] = homogeneousMarkersMany([{target, totals: first.remaining}], 1);
  assert.equal(second.remaining.length, 0);
  const rows = [...first.rows, ...second.rows].sort((a, b) => a[1] - b[1]);
  assert.deepEqual(rows.map(row => row[1]), missing);
  let finiteEdges = 0;
  let prefixPalettes = 0;
  let maxAnchors = 0;
  for (const [m, c, a, b, d, code] of rows) {
    const result = verifyGraph([m], c, a, b, d, code);
    finiteEdges += result.edges;
    prefixPalettes += result.patterns;
    maxAnchors = Math.max(maxAnchors, result.order);
  }
  const rowsSha256 = digest(rows);
  assert.equal(rowsSha256, "8cce9bf76b2b58d1fca0521afce5df7c1f2d26b102a6b3d8db19055d8225a18b");
  return {
    target, host: {vertices: 70, edges: host.edges, girth: host.girth}, sparsity,
    base, cutoff, need, required: missing.length, largestRequired: missing.at(-1),
    phases: [first.rows.length, second.rows.length], rows,
    finiteEdges, prefixPalettes, maxAnchors, rowsSha256, requiredTotalsSha256: digest(missing),
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verify464(), null, 2));
}

export {starRequirements, capacity};
