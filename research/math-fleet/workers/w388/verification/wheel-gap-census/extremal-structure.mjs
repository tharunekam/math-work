import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { census } from './census-extremal-gaps.mjs';

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

const data = JSON.parse(readFileSync(new URL('./extremal-census/maximum-starts-73.json', import.meta.url)));
assert.equal(data.starts.length, 24);
assert.equal(new Set(data.starts).size, 24);
const P = BigInt(data.oldPeriod);
const Q = BigInt(data.newPeriod);
const oldPrimes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71];
assert.equal(oldPrimes.reduce((product, p) => product * BigInt(p), 1n), P);
assert.equal(P * 73n, Q);
const patterns = {};
for (const decimal of data.starts) {
  const x = BigInt(decimal);
  assert.ok(0n <= x && x < Q);
  const old = [], current = [];
  for (let i = 0; i <= data.distance; i++) {
    if (gcd(x + BigInt(i), P) === 1n) old.push(i);
    if (gcd(x + BigInt(i), Q) === 1n) current.push(i);
  }
  assert.deepEqual(current, [0, 190]);
  const pattern = old.slice(1).map((v, index) => v - old[index]).join(',');
  patterns[pattern] = (patterns[pattern] ?? 0) + 1;
}
assert.deepEqual(patterns, { '10,146,34': 12, '34,146,10': 12 });
console.log(JSON.stringify({ q: 73, checkedStarts: data.starts.length, patterns }));

for (const [width, expected] of [[188,[0,0,0]], [186,[0,0,0]], [184,[0,48,0]]]) {
  const result = census(73, width, true);
  assert.deepEqual(result.total.map(Number), expected);
  console.log(JSON.stringify(result));
}

// Compare both CRT count modes against direct full-period unit enumeration.
function directWheel(q) {
  const primes = [2, 3, 5, 7, 11, 13, 17, 19];
  const P = primes.filter(p => p < q).reduce((a, p) => a * p, 1), Q = P * q;
  const old = new Uint8Array(Q).fill(1);
  for (const p of primes.filter(p => p < q)) {
    for (let i = 0; i < Q; i += p) old[i] = 0;
  }
  const counts = new Map();
  let max = 0, population = 0, left = 1;
  for (let right = 3; right <= Q + 1; right += 2) {
    if (!old[right % Q] || right % q === 0) continue;
    population++;
    max = Math.max(max, right - left);
    let deleted = 0;
    for (let t = left + 2; t <= right; t += 2) {
      const isEnd = t === right;
      if (!isEnd && old[t % Q]) deleted++;
      const key = (t - left) + '/' + isEnd;
      const row = counts.get(key) ?? [0, 0, 0];
      row[deleted]++;
      counts.set(key, row);
    }
    left = right;
  }
  for (let width = 2; width <= max + 2; width += 2) {
    for (const rightUnit of [true, false]) {
      const expected = counts.get(width + '/' + rightUnit) ?? [0, 0, 0];
      assert.deepEqual(census(q, width, rightUnit).total.map(Number), expected);
    }
  }
  return { q, period: Q, population, maximum: max, countChecks: max + 2 };
}
for (const q of [7, 11, 13, 17, 19]) console.log(JSON.stringify(directWheel(q)));
