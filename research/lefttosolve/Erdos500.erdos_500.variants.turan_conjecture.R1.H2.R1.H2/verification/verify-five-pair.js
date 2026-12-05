"use strict";

const fs = require("node:fs");
const assert = require("node:assert/strict");

const pairMasks = [3, 5, 6, 9, 10, 12];

function verifyHost(host) {
  const n = host.vertices;
  assert.equal(n, 8);
  const pivot = host.pivot;
  const columns = host.columns;
  const rows = host.rows;
  const validVertex = v => Number.isInteger(v) && v >= 0 && v < n;
  assert(Number.isInteger(n) && n > 0 && n < 31);
  assert([pivot, ...columns, ...rows].every(validVertex));
  assert.equal(columns.length, 4);
  assert.equal(new Set([pivot, ...columns]).size, 5);
  assert.equal(new Set(rows).size, 5);
  const masks = new Set();
  for (const triple of host.edges) {
    assert(triple.length === 3 && triple.every(validVertex));
    assert(triple[0] < triple[1] && triple[1] < triple[2]);
    const mask = triple.reduce((s, v) => s | (1 << v), 0);
    assert(!masks.has(mask));
    masks.add(mask);
  }
  const counts = Array(5).fill(0);
  for (let s = 0; s < (1 << n); s++) {
    const vertices = Array.from({length: n}, (_, i) => i).filter(i => (s >> i) & 1);
    if (vertices.length !== 4) continue;
    const count = vertices.filter(i => masks.has(s ^ (1 << i))).length;
    counts[count]++;
  }
  assert.deepEqual(counts, [5, 0, 40, 25, 0]);
  assert.equal(masks.size, 31);
  assert.deepEqual(counts, host.quartet_counts);
  assert.equal(counts.reduce((a, b) => a+b, 0), host.quartets_replayed);

  const edge = (a, b, c) => Number(masks.has((1 << a) | (1 << b) | (1 << c)));
  const ordered = Array(5).fill(0);
  for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) {
    for (let c = 0; c < n; c++) for (let d = 0; d < n; d++) {
      ordered[edge(a,b,c) + edge(a,b,d) + edge(a,c,d) + edge(b,c,d)]++;
    }
  }
  assert.equal(ordered[1] + ordered[4], 0);
  const traces = Array.from({length: n}, (_, r) =>
    columns.reduce((s, c, j) => s | (edge(pivot, r, c) << j), 0));
  assert.deepEqual(traces, host.all_traces);
  assert.deepEqual(rows.map(r => traces[r]), [3, 5, 6, 9, 10]);
  assert(!traces.includes(12));
  assert.deepEqual(host.witness_masks, rows.map(r => traces[r]));
  assert.deepEqual(host.pair_trace_masks, pairMasks.filter(m => traces.includes(m)));
  assert.equal(host.missing_pair_mask, 12);
  const omitted = new Set();
  for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) {
    for (let c = 0; c < 4; c++) for (let d = 0; d < 4; d++) {
      const perm = [a,b,c,d];
      if (new Set(perm).size !== 4) continue;
      const relabeled = traces.map(t => perm.reduce((s, j, k) => s | (((t >> j) & 1) << k), 0));
      const missing = pairMasks.filter(mask => !relabeled.includes(mask));
      assert.equal(missing.length, 1);
      omitted.add(missing[0]);
    }
  }
  assert.deepEqual(Array.from(omitted).sort((a,b) => a-b), pairMasks);
  return {vertices: n, edges: masks.size, quartets: counts, ordered_quartets: ordered, traces};
}

// In a seven-vertex host at most two witness rows lie outside the pivot and the
// four columns. Permit their masks independently. This relaxes their shared
// adjacency constraint and gives an upper bound. Clean links forbid induced 2K2.
function checkSevenVertexBound() {
  const edges = [[0,1], [0,2], [1,2], [0,3], [1,3], [2,3]];
  const hasMatching = adj => {
    const n = adj.length;
    for (let s = 0; s < 1 << n; s++) {
      const v = Array.from({length:n}, (_, i)=>i).filter(i => (s >> i) & 1);
      if (v.length === 4 && v.every(x => v.filter(y => adj[x][y]).length === 1)) return true;
    }
    return false;
  };
  let maximum = 0;
  let eligibleGraphs = 0;
  for (let g = 0; g < 64; g++) {
    const adj = Array.from({length: 4}, () => Array(4).fill(false));
    edges.forEach(([a,b], i) => adj[a][b] = adj[b][a] = Boolean(g >> i & 1));
    if (hasMatching(adj)) continue;
    eligibleGraphs++;
    const traces = adj.map(row => row.reduce((s, b, i) => s | (Number(b) << i), 0));
    const onColumns = new Set(traces.filter(m => pairMasks.includes(m)));
    const fresh = pairMasks.filter(mask => {
      if (onColumns.has(mask)) return false;
      const augmented = adj.map((row,i) => [...row, Boolean(mask >> i & 1)]);
      augmented.push([...augmented.map(row => row[4]), false]);
      return !hasMatching(augmented);
    });
    maximum = Math.max(maximum, onColumns.size + Math.min(2, fresh.length));
  }
  assert.equal(maximum, 4);
  return {column_graphs: 64, matching_free_column_graphs: eligibleGraphs, upper_bound: maximum};
}

function main(data) {
  const d = JSON.parse(data);
  assert.equal(d.source_revision, "a3c94f74e799879d6183ca7a9c357f69c1e30ed9");
  return {
    minimum_witness: verifyHost(d),
    smaller_graphs: checkSevenVertexBound()
  };
}

if (require.main === module) console.log(JSON.stringify(main(fs.readFileSync(process.argv[2], "utf8")), null, 2));
