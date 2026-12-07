"use strict";
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const unit = 1000000000n;
const logUnit = 1n << 70n;
const floor = (a,b) => a < 0n ? -((-a+b-1n)/b) : a/b;

function makePlane(reference, naturalPermanent, logBounds) {
  const n = reference.order;
  const weights = reference.weightByDistance;
  const counts = reference.occupancyNumerator.map(BigInt);
  const per = BigInt(reference.permanent);
  assert.equal(BigInt(reference.occupancyDenominator),per);
  assert.equal(counts.reduce((a,b) => a+b,0n),BigInt(n)*per);
  assert.equal(weights.length,n);
  let constant = per*logBounds(per,BigInt(naturalPermanent))[0];
  const costs = Array.from({length:n},() => Array(n).fill(0));
  const denominator = logUnit*per;
  for (let d=1;d<n;d++) {
    constant += counts[d]*logBounds(BigInt(d),BigInt(weights[d]))[0];
    for (let j=1;j<n;j++) {
      const log = logBounds(BigInt(j),BigInt(d))[0];
      const value = floor(unit*counts[d]*log,denominator);
      assert(Number.isSafeInteger(Number(value)));
      costs[d][j]=Number(value);
    }
  }
  const base = Number(floor(unit*constant,denominator));
  assert(Number.isSafeInteger(base));
  return {base,cost:costs};
}
if (require.main===module) {
  const [input,p0,tangent] = process.argv.slice(2);
  if (!input||!p0||!tangent) throw Error("usage: node gibbs-plane.js reference.json naturalPermanent path/to/column-block-capacity/tangent.js");
  const ref=JSON.parse(fs.readFileSync(input,"utf8"));
  console.log(JSON.stringify(makePlane(ref,p0,require(path.resolve(tangent)).logBounds)));
}
module.exports={makePlane};
