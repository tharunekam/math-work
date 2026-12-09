"use strict";

const assert = require("node:assert/strict");
const { makeAdaptivePrefixSearch } = require("./adaptive-odd-crt.cjs");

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

for (const [level, catalog, checked, cutoff] of [
  [3, "10000", "1000", 5],
  [4, "10000", "2000", 6],
  [5, "10000", "1000", 7],
  [5, "10000", "0", 7]
]) {
  const search = makeAdaptivePrefixSearch(level, catalog, cutoff, 0, 10000, 0, Infinity, checked);
  const result = search.run(0, search.totalPatterns);
  const observed = [...new Set(result.potential.map(row => row.m))]
    .sort((left, right) => Number(BigInt(left) - BigInt(right)));
  const expected = [];
  for (let m = 1n; m <= BigInt(checked); m++) {
    if (factorCount(m * (m + 1n)) >= level) expected.push(String(m));
  }
  assert.deepEqual(observed, expected);
  assert.equal(result.unresolved.length, 0);
  console.log(JSON.stringify({
    level, catalog, checked, cutoff,
    classes: search.totalPatterns,
    distinct_positive: observed.length,
    potential_occurrences: result.potential.length,
    pruned: result.product_pruned_nodes,
    unresolved: result.unresolved.length
  }));
}
assert.throws(() => makeAdaptivePrefixSearch(3, "1000", 5, 0, 10000, 0, Infinity, "1001"));
assert.throws(() => makeAdaptivePrefixSearch(3, "1000", 5, 0, 10000, 0, Infinity, "-1"));
