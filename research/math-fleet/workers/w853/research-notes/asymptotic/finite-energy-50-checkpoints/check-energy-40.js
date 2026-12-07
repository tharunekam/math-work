"use strict";
const assert = require("node:assert/strict");
const {makeTangent} = require("../../../arithmetic/column-block-capacity/tangent");
const natural = require("../../../arithmetic/natural-normalized-21-169.json");
const graph = require("./energy-40-graph/natural-graph-40.json");
const receipts = require("./energy-40-independent.json");
const n = 50, energy = 40;
const reference = natural.rows.find(row => row.order === n).permanent;
assert.equal(graph.leaves.length, 6);
assert.equal(receipts.length, 6);
assert.equal(new Set(graph.leaves.map(f => f.join(","))).size, 6);
for (const [i, f] of graph.leaves.entries()) {
  assert.equal(f.length, n);
  assert.equal(f[0], 0);
  assert.equal(new Set(f).size, n);
  assert(f.every(v => Number.isInteger(v) && v >= 0 && v < n));
  assert.equal(f.reduce((s, v, j) => s + (v-j)**2, 0), energy);
  const r = receipts[i];
  assert.equal(r.leaf, i);
  assert.deepEqual(r.groups, [17, 8, 8, 17]);
  const plane = makeTangent(f, r.groups, reference, r.column_weights);
  assert(plane);
  const lower = plane.lower(f);
  assert.equal(String(plane.scale), r.scale);
  assert.equal(String(lower), r.bound_numerator);
  assert.equal(String(lower * 1000000000n / plane.scale), r.log_lower_billionths);
  assert(lower * 256n * BigInt(n*n) > BigInt(energy) * plane.scale);
}
console.log("All six order-50, energy-40 permutations pass the exact tangent comparison.");
