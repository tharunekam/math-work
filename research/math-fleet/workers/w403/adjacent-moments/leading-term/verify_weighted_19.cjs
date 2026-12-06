"use strict";

const assert = require("node:assert/strict");
const {neighborhoods, replay} = require("./verify_weighted_21.cjs");

function verifyPartition(grid, partition, expected) {
  const expectedOrder = grid.orientations.map(([p, q]) => p + "/" + (q - 2));
  const selections = new Map();
  for (const [key, groupIndex] of Object.entries(partition.overrides || {})) {
    assert(expectedOrder.includes(key), "unexpected override " + key);
    assert(Number.isInteger(groupIndex) && groupIndex > 0 &&
      groupIndex < partition.options.length, "invalid precision group for " + key);
    selections.set(key, groupIndex);
  }
  const rows = new Map();
  partition.options.forEach((options, groupIndex) => {
    const orientations = grid.orientations.filter(([p, q]) =>
      (selections.get(p + "/" + (q - 2)) || 0) === groupIndex);
    assert(orientations.length > 0, "empty precision group");
    for (const row of replay({...grid, orientations}, options)) {
      rows.set(row.ordinary + "/" + row.exceptional, row);
    }
  });
  assert.deepEqual(expectedOrder.map(key => rows.get(key)), expected);
}

function verify(certificate, secondPrecision = true) {
  const grid = neighborhoods(certificate.minimum_exponent);
  assert.deepEqual(grid.weights, certificate.weights);
  assert.deepEqual(grid.neighbors, certificate.factorial_neighbors);
  verifyPartition(grid, certificate.first_partition, certificate.first);
  if (secondPrecision) {
    verifyPartition(grid, certificate.second_partition, certificate.second);
    assert.deepEqual(certificate.first.map(row => row.last), certificate.second.map(row => row.last));
  }
  return grid.orientations.length;
}

module.exports = {verify};
if (require.main === module) {
  const certificate = require("./weighted-separation-19.json");
  const count = verify(certificate, process.argv.includes("--second-precision"));
  console.log("Closed " + count + " orientations at minimum exponent " + certificate.minimum_exponent + ".");
}
