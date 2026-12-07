// Finite checks of the residue weights and the registered floor-cutoff count.
// Run: node residue_counts.mjs
import assert from 'node:assert/strict';

const modulus = 3;
const period = [];
let x = 0, y = 1;
do {
  period.push(x);
  [x, y] = [y, (x + y) % modulus];
} while (x !== 0 || y !== 1 || period.length % 3 !== 0);
const histogram = [0, 0, 0];
for (let i = 0; i < period.length; i++) {
  for (let j = 0; j < period.length; j++) {
    if (i % 3 || j % 3) histogram[(period[i] + period[j] ** 2) % 3]++;
  }
}
assert.deepEqual(histogram, [176, 144, 192]);
const units = [1, 2];
function weights(power) {
  return histogram.map((_, a) => units.reduce(
    (total, u) => total + histogram[(a + modulus - u ** power % modulus) % modulus], 0));
}
assert.deepEqual(weights(1), [336, 368, 320]);
assert.deepEqual(weights(2), [384, 352, 288]);
console.log(JSON.stringify({period: period.length, histogram, unit: weights(1), square: weights(2), denominator: 1024}));

const limits = [2000000, 100000000, 10000000000, 1000000000000];
const maxPrime = Math.floor(Math.sqrt(Math.max(...limits)));
const least = new Uint32Array(Math.max(maxPrime, limits[0]) + 1);
for (let p = 3; p * p < least.length; p += 2) {
  if (least[p]) continue;
  for (let k = p*p; k < least.length; k += 2*p) {
    if (!least[k]) least[k] = p;
  }
}
const fib = [1, 2];
while (fib.at(-1) <= 2*maxPrime) fib.push(fib.at(-1) + fib.at(-2));
const distinct = new Set();
for (const f of fib) {
  for (const g of fib) {
    if (g*g > 2*maxPrime-f) break;
    if (f%2 || g%2) distinct.add(f+g*g);
  }
}
const shifts = [0,1,2].map(b => [...distinct].filter(h => h%3 === b).sort((a,b) => a-b));
function prefix(values, last) {
  let lo = 0, hi = values.length;
  while (lo < hi) {
    const mid = Math.floor((lo+hi)/2);
    if (values[mid] <= last) lo = mid+1;
    else hi = mid;
  }
  return lo;
}
function addByResidue(counts, residual, maxShift) {
  for (let b = 0; b < 3; b++) counts[(residual+b)%3] += prefix(shifts[b], maxShift);
}
for (const limit of limits) {
  const counts = [0,0,0];
  for (let p = 3; p*p < limit; p+=2) {
    if (!least[p]) addByResidue(counts, p*p, Math.min(2*p, limit-p*p));
  }
  if (limit === limits[0]) {
    const allComposites = [0,0,0];
    for (let r = 9; r < limit; r+=2) {
      const p = least[r];
      if (p) addByResidue(allComposites, r, Math.min(limit, (p+1)**2-1)-r);
    }
    assert.deepEqual(counts, allComposites);
    assert.equal(counts.reduce((a,b) => a+b,0), 17868);
  }
  console.log(JSON.stringify({limit, counts}));
}
