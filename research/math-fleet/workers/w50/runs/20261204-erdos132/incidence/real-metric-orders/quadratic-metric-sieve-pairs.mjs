// Enumerate pairs of imaginary quadratic discriminants in increasing absolute value.
// The primary sieve instead enumerates divisors of each positive discriminant.
import assert from 'node:assert/strict';

const limit = 10000;
function squarefree(n) {
  for (let p = 2; p * p <= n; p++) {
    if (n % (p * p) === 0) return false;
  }
  return true;
}
function gcd(a, b) {
  return b === 0 ? a : gcd(b, a % b);
}
function character(d, p) {
  const residue = ((d % (p === 2 ? 8 : p)) + (p === 2 ? 8 : p)) % (p === 2 ? 8 : p);
  if (d % p === 0) return 0;
  if (p === 2) return residue === 1 || residue === 7 ? 1 : -1;
  return residue === 1 ? 1 : -1;
}
function inertAtDegreeOnePrime(d, e, p) {
  const symbols = [character(d, p), character(e, p)];
  return symbols.includes(-1) && !symbols.includes(1);
}

const negative = [];
for (let t = 1; t <= 4 * limit; t++) {
  const odd = t % 4 === 3 && squarefree(t);
  const even = t % 4 === 0 && [2, 3].includes((4 - (t / 4) % 4) % 4) && squarefree(t / 4);
  if (odd || even) negative.push(-t);
}
let pairs = 0;
const hasCandidate = new Set();
const survives = new Set();
for (let i = 0; i < negative.length && negative[i] ** 2 <= 4 * limit; i++) {
  const d = negative[i];
  for (let j = i; j < negative.length && d * negative[j] <= 4 * limit; j++) {
    const e = negative[j];
    if (gcd(-d, -e) !== 1) continue;
    const discriminant = d * e;
    const m = discriminant % 4 === 0 ? discriminant / 4 : discriminant;
    if (m < 2 || m > limit) continue;
    pairs++;
    hasCandidate.add(m);
    if (!inertAtDegreeOnePrime(d,e,2) && !inertAtDegreeOnePrime(d,e,3)) survives.add(m);
  }
}
let fields = 0;
for (let m = 2; m <= limit; m++) if (squarefree(m)) fields++;
const result = { fields, pairs, withCandidate: hasCandidate.size, survives: survives.size, disposed: fields - survives.size };
assert.deepEqual(result, { fields: 6082, pairs: 9520, withCandidate: 4573, survives: 2336, disposed: 3746 });
console.log(JSON.stringify(result));
