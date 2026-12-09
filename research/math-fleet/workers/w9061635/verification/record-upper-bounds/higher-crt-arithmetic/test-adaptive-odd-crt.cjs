"use strict";
const assert = require("node:assert/strict");
const { makeAdaptivePrefixSearch } = require("./adaptive-odd-crt.cjs");

for (const [level, upper, cutoff, threshold] of [[2,100,1,4],[3,1000,3,8],[4,2000,5,16],[5,10000,7,32]]) {
  const search = makeAdaptivePrefixSearch(level, String(upper), cutoff, 0, threshold);
  const actual = search.run(0, search.totalPatterns);
  const expected = [];
  for (let m = 1; m <= upper; m++) {
    let residual = m * (m + 1), factors = 0;
    for (let p = 2; p * p <= residual; p++) {
      if (residual % p !== 0) continue;
      factors++;
      do { residual /= p; } while (residual % p === 0);
    }
    if (residual > 1) factors++;
    if (factors >= level) expected.push(m);
  }
  assert.deepEqual(actual.potential.map(row => Number(row.m)).sort((a,b) => a-b), expected);
  assert.equal(actual.unresolved.length, 0);
  console.log(JSON.stringify({ level, upper, positive: expected.length, unresolved: 0 }));
}

for (const [level, upper, cutoff] of [[3,1000,3],[4,2000,5]]) {
  const all = makeAdaptivePrefixSearch(level, String(upper), cutoff, 0, 16);
  const original = all.run(0, all.totalPatterns);
  const combined = [];
  let raw = 0;
  for (let start = 0; start < all.totalPatterns; start += 3) {
    const stop = Math.min(start + 3, all.totalPatterns);
    const part = makeAdaptivePrefixSearch(level, String(upper), cutoff, 0, 16, start, stop);
    const result = part.run(start, stop);
    assert.equal(result.unresolved.length, 0);
    combined.push(...result.potential.map(row => row.m));
    raw += result.unfiltered;
  }
  assert.deepEqual(combined.sort(), original.potential.map(row => row.m).sort());
  assert.equal(raw, original.unfiltered);
}
