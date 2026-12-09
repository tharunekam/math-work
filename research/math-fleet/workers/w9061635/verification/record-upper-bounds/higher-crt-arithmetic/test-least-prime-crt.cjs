"use strict";
const assert = require("node:assert/strict");
const { makeLeastPrimeSearch } = require("./least-prime-crt.cjs");
function factorCount(value) {
  let remaining = value;
  let count = 0;
  for (let prime = 2n; prime * prime <= remaining; prime++) {
    if (remaining % prime === 0n) {
      count++;
      while (remaining % prime === 0n) remaining /= prime;
    }
  }
  return count + Number(remaining > 1n);
}
for (const [level, upper, threshold] of [
  [2, 1000, 1000], [3, 1000, 10], [4, 1000, 10],
  [5, 10000, 100], [5, 10000, 1000], [5, 0, 1000]
]) {
  const search = makeLeastPrimeSearch(level, String(upper), threshold);
  const result = search.run(0, search.totalPatterns);
  const actual = [...new Set(result.potential.map(row => row.m))]
    .sort((left, right) => Number(BigInt(left) - BigInt(right)));
  const expected = [];
  for (let m = 1n; m <= BigInt(upper); m++) {
    if (factorCount(m * (m + 1n)) >= level) expected.push(String(m));
  }
  assert.deepEqual(actual, expected);
  assert.equal(result.unresolved.length, 0);
  console.log(JSON.stringify({ level, upper, threshold, total: search.totalPatterns,
    positives: actual.length, occurrences: result.potential.length }));
}
