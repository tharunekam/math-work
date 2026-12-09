"use strict";
const assert = require("node:assert/strict");
const { makeAdaptivePrefixSearch } = require("./adaptive-crt.cjs");

for (const [level, upper, cutoff, threshold] of [[2,100,1,4],[3,1000,3,8],[4,2000,5,16],[5,10000,7,32]]) {
  const search = makeAdaptivePrefixSearch(level, String(upper), cutoff, 0, threshold);
  const result = search.run(0, search.patterns.length);
  const actual = result.potential.map(row => Number(row.m)).sort((a, b) => a - b);
  const expected = [];
  for (let m = 1; m <= upper; m++) {
    let residual = m * (m + 1), count = 0;
    for (let prime = 2; prime * prime <= residual; prime++) {
      if (residual % prime !== 0) continue;
      count++;
      do { residual /= prime; } while (residual % prime === 0);
    }
    if (residual > 1) count++;
    if (count >= level) expected.push(m);
  }
  assert.deepEqual(actual, expected);
  assert.equal(result.unresolved.length, 0);
  console.log(JSON.stringify({ level, upper, cutoff, threshold, positives: actual.length,
    refined: result.refined_nodes, leaves: result.leaves, unresolved: 0 }));
}
