"use strict";

const assert = require("node:assert/strict");
const {neighborhoods, replay} = require("./verify_weighted_21.cjs");
const {exactFactorialHeads} = require("./large_order_prefix.cjs");
const {replayLinearWindows} = require("./linear_order_windows.cjs");
const meta = require("./weighted-separation-16-residual.json");

const rowColumns = ["ordinary", "exceptional", "nodes", "peak", "last", "stages"];
const stageColumns = ["start", "end", "parents", "nodes", "peak", "last", "remaining"];
const key = (p, q) => p + "/" + (q - 2);

function pack(row) {
  return [row.ordinary, row.exceptional, row.nodes, row.peak, row.last,
    row.stages.map(stage => stageColumns.map(column => stage[column]))];
}

function verifyPartition(grid, specification, expected) {
  const members = new Set(grid.orientations.map(([p,q]) => key(p,q)));
  const computed = new Map();
  for (const [member, index] of Object.entries(specification.overrides)) {
    assert(members.has(member) && Number.isInteger(index) &&
      index > 0 && index < specification.options.length);
  }
  specification.options.forEach((options, index) => {
    const orientations = grid.orientations.filter(([p, q]) =>
      (specification.overrides[key(p,q)] || 0) === index);
    assert(orientations.length > 0);
    for (const row of replay({...grid, orientations}, options)) {
      computed.set(row.ordinary + "/" + row.exceptional, pack(row));
    }
  });
  const rows = grid.orientations.map(([p,q]) => computed.get(key(p,q)));
  assert.deepEqual(rows, expected);
  return rows;
}

const grid = neighborhoods(16);
assert.deepEqual(grid.weights, require("./weighted-separation-16-weights.json"));
assert.deepEqual(grid.neighbors, require("./weighted-separation-16-neighbors.json"));
assert.deepEqual(meta.row_columns, rowColumns);
assert.deepEqual(meta.stage_columns, stageColumns);
assert.deepEqual(meta.residual_cardinalities, [[13260659,305781],[9201287,450517]]);
assert.equal(grid.orientations.length, meta.broad_count);
const rest = new Set(meta.residual_cardinalities.map(([c,n]) => c + "/" + n));
const orientations = grid.orientations.filter(([p,q]) => !rest.has(key(p,q)));
assert.equal(orientations.length + rest.size, grid.orientations.length);
assert.equal(orientations.length, meta.resolved_count);
const restricted = {...grid, orientations};
const first = verifyPartition(restricted, meta.first_partition, require("./weighted-separation-16-first.json"));
assert.equal(first.reduce((sum, row) => sum + row[2], 0), meta.first_nodes);
if (process.argv.includes("--second-precision")) {
  const second = verifyPartition(restricted, meta.second_partition, require("./weighted-separation-16-second.json"));
  assert.deepEqual(first.map(row => row[4]), second.map(row => row[4]));
  assert.equal(second.reduce((sum, row) => sum + row[2], 0), meta.second_nodes);
}
if (process.argv.includes("--open-frontiers")) {
  const record = require("./weighted-separation-16-open-frontiers.json");
  const {headBits, maxHeight, guardBits, extraBits} = record.options;
  const heads = exactFactorialHeads(record.head_orders.flat(), headBits);
  for (const expected of record.frontiers) {
    assert(rest.has(expected.ordinary + "/" + expected.exceptional));
    const run = replayLinearWindows(expected.ordinary, expected.exceptional+2,
      16, heads, maxHeight, guardBits, extraBits);
    assert.deepEqual(run.stages, expected.stages);
    assert.equal(run.nodes, expected.nodes);
    assert.equal(run.peak, expected.peak);
    assert.equal(run.remaining, expected.remaining);
  }
}
console.log("Excluded " + orientations.length + " orientations at exact minimum exponent 16; " +
  rest.size + " specified cardinality pairs remain.");
