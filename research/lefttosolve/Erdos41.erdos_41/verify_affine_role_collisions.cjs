'use strict';

const assert = require('node:assert/strict');
const sites = [1, 4, 16, 64, 256];
const moduli = [2, 7, 4093];
const subsets = Array.from({length: 1 << sites.length}, (_, mask) =>
  sites.map((_, i) => i).filter(i => mask & (1 << i)));
const count = {orderedRolePairs: 0, orderedRoleTriples: 0, signedRows: 0, modularIdentities: 0};

function common(left, right) {
  return left.filter(site => right.includes(site));
}

function powerSum(histogram) {
  let total = 0;
  for (const n of histogram.values()) total += n * n;
  return total;
}

function add(histogram, key) {
  histogram.set(key, (histogram.get(key) || 0) + 1);
}

function enumerate(roles, row, signMask, fn, index = 0, total = 0) {
  if (index === roles.length) {
    fn(total);
    return;
  }
  const sign = signMask & (1 << index) ? -1 : 1;
  for (const site of roles[index]) enumerate(roles, row, signMask, fn, index + 1, total + sign * row[site]);
}

function check(roles, row, exact) {
  let allPositive;
  for (let signs = 0; signs < 1 << roles.length; signs++) {
    const asIntegers = new Map();
    const residueHistograms = moduli.map(() => new Map());
    enumerate(roles, row, signs, total => {
      add(asIntegers, total);
      for (let k = 0; k < moduli.length; k++) {
        const q = moduli[k];
        add(residueHistograms[k], ((total % q) + q) % q);
      }
    });
    assert.equal(powerSum(asIntegers), exact);
    const modularCounts = residueHistograms.map(powerSum);
    if (signs === 0) allPositive = modularCounts;
    assert.deepEqual(modularCounts, allPositive);
    assert.equal(modularCounts.at(-1), exact);
    for (const v of modularCounts) assert.ok(v >= exact);
    count.signedRows++;
    count.modularIdentities += moduli.length;
  }
}

const rows = [sites, sites.map(x => Math.floor((15 * x + 2) / 4))];
for (const row of rows) {
  assert.ok(3 * (Math.max(...row) - Math.min(...row)) < moduli.at(-1));
  for (const A of subsets) for (const B of subsets) {
    const ab = common(A, B);
    const i = ab.length;
    const s = A.length;
    const u = B.length;
    check([A, B], row, s * u + i * (i - 1));
    count.orderedRolePairs++;
    for (const C of subsets) {
      const j = common(A, C).length;
      const k = common(B, C).length;
      const t = common(ab, C).length;
      const v = C.length;
      const exact = s * u * v + v * i * (i - 1) + u * j * (j - 1) + s * k * (k - 1)
        + 2 * i * j * k - 2 * t * (i + j + k) + 4 * t;
      check([A, B, C], row, exact);
      count.orderedRoleTriples++;
    }
  }
}
console.log(JSON.stringify({sites, rows, moduli, ...count}, null, 2));
