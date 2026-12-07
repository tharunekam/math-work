'use strict';
const assert = require('node:assert/strict');

function minimumPartitionCosts(q, limit) {
  let pairs = Infinity, weighted = Infinity;
  for (let twos = 0; twos <= limit; twos++) {
    for (let threes = 0; twos + threes <= limit; threes++) {
      for (let fives = 0; twos + threes + fives <= limit; fives++) {
        if (2 * twos + 3 * threes + 5 * fives !== q) continue;
        const z = twos + threes + fives;
        const k = twos + 3 * threes + 10 * fives;
        pairs = Math.min(pairs, k);
        weighted = Math.min(weighted, 6 * k + 5 * z - q);
      }
    }
  }
  return {pairs, weighted};
}
function affordable(q, r, ordinaryLimit, specialLimit, specialCount) {
  const v = 14 - r, u = 13 - v, residual = 66 - q - v;
  const single = 14 - 2 * r;
  if (specialCount > single) return false;
  let pairs = 2 * q * r, weighted = 5 * q * u + 12 * q * r;
  for (const [n, limit] of [[specialCount, specialLimit],
                           [single - specialCount, ordinaryLimit]]) {
    if (!n) continue;
    const cost = minimumPartitionCosts(q, limit);
    pairs += n * cost.pairs;
    weighted += n * cost.weighted;
  }
  return 2 * pairs <= q * (q - 1) &&
         weighted <= 3 * q * (q - 1) + 13 * residual;
}
const exterior = [], ordinary = [], interior = [];
for (let h = 4; h <= 13; h++) {
  const limit = 13 - Math.ceil(13 / (h - 2));
  const mixedLimit = Math.min(limit, 13 - Math.ceil((h - 1) / 2));
  for (const q of [25, 30, 35]) for (let r = 1; r <= 7; r++) {
    const count = Math.max(0, h - r, 2 * h - 14);
    if (affordable(q, r, limit, mixedLimit, count)) exterior.push([h, q, r]);
    if (h !== 7) continue;
    if (affordable(q, r, limit, limit, 0)) ordinary.push([q, r]);
    if (r <= 2 && affordable(q, r, limit, 9, 8 - 2 * r)) interior.push([q, r]);
  }
}
assert.deepEqual(exterior, [[7,25,1], [7,25,2], [7,30,1], [7,30,2]]);
assert.deepEqual(ordinary, [[25,1], [25,2], [30,1], [30,2]]);
assert.deepEqual(interior, []);
console.log(JSON.stringify({exterior, ordinary, interior}));
