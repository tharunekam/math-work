"use strict";

const assert = require("node:assert/strict");
const {exactFactorialHeads} = require("./large_order_prefix.cjs");
const {replayLinearWindows} = require("./shared_prefix_windows.cjs");
const certificate = require("./weighted-separation-16-final.json");
const residual = require("./weighted-separation-16-residual.json").residual_cardinalities;
const grid = require("./weighted-separation-16-neighbors.json");

function verify(profile) {
  const {headBits,maxHeight,guardBits,extraBits} = profile.options;
  const orders = profile.rows.map(row => [row.ordinary,row.exceptional+2]);
  const keys = pairs => pairs.map(([p,q]) => p+"/"+q).sort();
  assert.deepEqual(keys(orders), keys(residual.map(([c,n])=>[c,n+2])));
  const heads = exactFactorialHeads(orders.flat(),headBits);
  const unit = 1n << BigInt(headBits-61);
  for (const expected of profile.rows) {
    const p=expected.ordinary,q=expected.exceptional+2;
    const pair=grid.find(row=>row.p===Math.min(p,q)&&row.q===Math.max(p,q));
    assert(pair && pair.exponents.includes(16));
    for (const [order,key] of [[pair.p,pair.kp],[pair.q,pair.kq]]) {
      const [lo,hi]=heads[order].map(BigInt);
      assert(BigInt(key)*unit<=lo && hi<=(BigInt(key)+2n)*unit);
    }
    const result=replayLinearWindows(p,q,16,heads,maxHeight,guardBits,extraBits);
    assert.equal(result.remaining,0);
    assert.deepEqual(result,expected);
  }
}

verify(certificate.first);
if (process.argv.includes("--second-precision")) verify(certificate.second);
console.log("Both residual minimum-16 cardinality pairs have empty frontiers.");
