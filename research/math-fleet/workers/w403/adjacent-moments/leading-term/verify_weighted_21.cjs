"use strict";

const {sortedKeys} = require("./separate_odd_factorials.cjs");
const {weightedSeparation,possiblePairs} = require("./weighted_order_separation.cjs");
const {exactFactorialHeads} = require("./large_order_prefix.cjs");
const {replayLinearWindows} = require("./linear_order_windows.cjs");

function neighborhoods(minimumExponent=21) {
  const last=13333335;
  const keys=sortedKeys(last);
  const weights=weightedSeparation(last,keys,minimumExponent);
  const neighbors=possiblePairs(weights,keys);
  const active=neighbors.filter(row=>row.exponents.includes(minimumExponent));
  const orientations=[];
  for (const {p,q} of active) {
    for (const [ordinary,exceptionalOrder] of [[p,q],[q,p]]) {
      if (ordinary%3!==1 && exceptionalOrder>=5) orientations.push([ordinary,exceptionalOrder]);
    }
  }
  return {weights,neighbors,active,orientations};
}

function replay(grid,options) {
  const {headBits,maxHeight,guardBits,extraBits}=options;
  const heads=exactFactorialHeads(grid.orientations.flat(),headBits);
  const gridUnit=1n<<BigInt(headBits-61);
  for (const {p,q,kp,kq} of grid.active) {
    for (const [order,key] of [[p,kp],[q,kq]]) {
      if (!heads[order]) continue;
      const [lower,upper]=heads[order].map(BigInt);
      if (BigInt(key)*gridUnit>lower || upper>(BigInt(key)+2n)*gridUnit)
        throw Error("Inconsistent factorial scaling");
    }
  }
  const rows=[];
  for (const [p,q] of grid.orientations) {
    const run=replayLinearWindows(p,q,grid.weights.base_minimum_exponent,heads,maxHeight,guardBits,extraBits);
    if (run.remaining) throw Error("Open prefix frontier "+[p,q].join("/"));
    rows.push({ordinary:p,exceptional:q-2,nodes:run.nodes,peak:run.peak,
      last:run.stages.at(-1).last,stages:run.stages});
  }
  return rows;
}

module.exports={neighborhoods,replay};
if (require.main===module) {
  const assert=require("node:assert/strict");
  const certificate=require("./weighted-separation-21.json");
  const grid=neighborhoods();
  assert.deepEqual(grid.weights,certificate.weights);
  assert.deepEqual(grid.neighbors,certificate.factorial_neighbors);
  assert.deepEqual(replay(grid,certificate.first_options),certificate.first);
  if (process.argv.includes("--second-precision")) {
    assert.deepEqual(replay(grid,certificate.second_options),certificate.second);
    assert.deepEqual(certificate.first.map(row=>row.last),certificate.second.map(row=>row.last));
  }
  console.log("All "+grid.orientations.length+" orientations excluded at minimum exponent 21.");
}
