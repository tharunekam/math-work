"use strict";

const assert=require("node:assert/strict");
const {neighborhoods,replay}=require("./verify_weighted_21.cjs");

function verify(certificate, secondPrecision) {
  const grid=neighborhoods(certificate.minimum_exponent);
  assert.deepEqual(grid.weights,certificate.weights);
  assert.deepEqual(grid.neighbors,certificate.factorial_neighbors);
  assert.deepEqual(replay(grid,certificate.first_options),certificate.first);
  if (secondPrecision) {
    assert.deepEqual(replay(grid,certificate.second_options),certificate.second);
    assert.deepEqual(certificate.first.map(row=>row.last),certificate.second.map(row=>row.last));
  }
  return grid.orientations.length;
}

module.exports={verify};
if (require.main===module) {
  const certificate=require("./weighted-separation-20.json");
  const count=verify(certificate,process.argv.includes("--second-precision"));
  console.log("All "+count+" orientations excluded at minimum exponent "+certificate.minimum_exponent+".");
}
