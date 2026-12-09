"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const baseline = require("./baseline.cjs").makeLeastPrimeSearch;
const projectedModule = require("./projected.cjs");
const variants = [
  ["baseline", baseline],
  ["inverse_cache", require("./inverse-cache.cjs").makeLeastPrimeSearch],
  ["projected", projectedModule.makeLeastPrimeSearch],
  ["bulk", require("./bulk.cjs").makeLeastPrimeSearch],
  ["projected_bulk", require("./projected-bulk.cjs").makeLeastPrimeSearch],
];

function mathematicalResult(result) {
  const copy = {...result};
  for (const key of ["earlyDivisions", "residualTests", "projectedLeaves",
      "projectedMatches", "reconstructedHalfSums"]) delete copy[key];
  return copy;
}

let comparisonCases = 0;
for (const level of [2,3,4,5,6,7]) {
  for (const upper of [0,100,1000,10000]) {
    const reference = baseline(level,String(upper),100);
    const expected = mathematicalResult(reference.run(0,reference.totalPatterns));
    for (const [,factory] of variants.slice(1)) {
      const search = factory(level,String(upper),100);
      assert.deepEqual(mathematicalResult(search.run(0,search.totalPatterns)),expected);
      comparisonCases++;
    }
  }
}

let seed = 9061635n;
function random() {
  seed = (seed*6364136223846793005n+1442695040888963407n)&((1n<<64n)-1n);
  return seed;
}
const fixtures = [];
for (let test = 0; test < 240; test++) {
  const bits = [16,42,70,120,200][test%5];
  const modulus = (1n<<BigInt(bits))+(random()&65535n);
  const count = 3+test%10;
  const entries = Array.from({length:count},(_,index) =>
    index%5===0 ? modulus-1n : index%7===0 ? 0n : random()*random()%modulus);
  const lower = test%3===0 ? 0n : random()%(modulus/4n);
  fixtures.push({modulus,entries,lower,upper:modulus/2n});
}
for (const modulus of [10000n,(1n<<40n)+1n,(1n<<90n)+17n]) {
  for (const lower of [0n,1n,2n,modulus/2n-1n]) {
    fixtures.push({modulus,entries:[0n,1n,modulus-1n,modulus-2n,modulus/2n,modulus/2n+1n],
      lower,upper:lower+1n});
  }
}
let projectedCases = 0;
for (const fixture of fixtures) {
  let sums = [0n];
  for (const value of fixture.entries) {
    sums = sums.concat(sums.map(previous=>(previous+value)%fixture.modulus));
  }
  const expected = sums.filter(value=>fixture.lower<=value&&value<=fixture.upper).map(String).sort();
  const actual = [];
  const counter = {halfEntries:0,projectedLeaves:0,projectedMatches:0,reconstructedHalfSums:0};
  assert(projectedModule.runProjectedPairs(fixture.entries,fixture.modulus,fixture.lower,
    fixture.upper,value=>actual.push(String(value)),counter));
  assert.deepEqual(actual.sort(),expected);
  projectedCases++;
}

const validatePositive = require("./validate-positive.cjs");
const positiveChecks = validatePositive(
  fs.readFileSync(path.join(__dirname,"positive-baseline.cjs"),"utf8"),
  fs.readFileSync(path.join(__dirname,"positive-inverse-cache.cjs"),"utf8"));
const benchmarks = [];
for (const [name,factory] of variants) {
  const search = factory(32,"1918481460488968448250429329",1000,0,3000,3000);
  const started = performance.now();
  const result = search.run(0,3000);
  benchmarks.push({name,seconds:(performance.now()-started)/1000,result});
}
console.log(JSON.stringify({comparisonCases,projectedCases,positiveChecks,benchmarks},null,2));
