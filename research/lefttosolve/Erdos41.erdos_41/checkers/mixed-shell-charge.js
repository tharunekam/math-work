"use strict";

const assert = require("node:assert/strict");

function isB3(row) {
  const sums = new Set();
  for (let i = 0; i < row.length; i++) {
    for (let j = i; j < row.length; j++) {
      for (let k = j; k < row.length; k++) {
        const sum = row[i] + row[j] + row[k];
        if (sums.has(sum)) return false;
        sums.add(sum);
      }
    }
  }
  return true;
}

function increment(map, key) {
  map.set(key, (map.get(key) || 0) + 1);
}

function audit(maxSite) {
  let b3Rows = 0;
  let records = 0;
  let orientedRecords = 0;
  let twoAttained = false;
  const fibreCounts = [0, 0, 0];
  for (let mask = 1; mask < 2 ** (maxSite + 1); mask++) {
    const row = [];
    for (let i = 0; i <= maxSite; i++) {
      if ((mask & (1 << i)) !== 0) row.push(i);
    }
    if (!isB3(row)) continue;
    b3Rows++;
    const fibres = new Map();
    const oriented = new Map();
    for (const old of row) {
      for (const high of row) {
        for (const neg of row) {
          if (old === neg || high === neg) continue;
          const value = old + high - neg;
          records++;
          increment(fibres, value);
          if (old <= high) {
            orientedRecords++;
            increment(oriented, value);
          }
        }
      }
    }
    for (const [value, count] of fibres) {
      assert.ok(count <= 2);
      assert.ok(!row.includes(value));
      assert.equal(oriented.get(value), 1);
      fibreCounts[count]++;
      if (count === 2) twoAttained = true;
    }
  }
  assert.ok(twoAttained);
  return {maxSite, b3Rows, records, orientedRecords,
    oneRecordFibres: fibreCounts[1], twoRecordFibres: fibreCounts[2]};
}

console.log(JSON.stringify(audit(16), null, 2));
