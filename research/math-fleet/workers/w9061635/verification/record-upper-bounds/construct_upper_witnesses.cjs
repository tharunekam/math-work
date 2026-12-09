"use strict";

// Construct the two upper witnesses. This search is not a proof of minimality.
const primes = [];
for (let n = 2; n < 10000; n++) {
  if (primes.every(p => p * p > n || n % p !== 0)) primes.push(n);
}
const plans = [
  { level: 24, fixed: primes.slice(0, 14), limit: 50000000000000000000n, sieve: 1000 },
  { level: 25, fixed: primes.slice(0, 17).filter(p => p !== 53), limit: 300000000000000000000n, sieve: 1200 }
];

function residueClasses(primeList) {
  let modulus = 1n, residues = [0n];
  for (const smallPrime of primeList) {
    const p = BigInt(smallPrime);
    let inverse = 1n;
    while ((modulus * inverse) % p !== 1n) inverse++;
    const next = [];
    for (const r of residues) {
      const x = r % p;
      next.push(r + modulus * (((p - x) * inverse) % p));
      next.push(r + modulus * (((p - 1n - x) * inverse) % p));
    }
    residues = next;
    modulus *= p;
  }
  return { modulus, residues };
}

function completeFactorization(n, largestSinglePrime = 0n) {
  const out = [];
  for (const q of primes) {
    const p = BigInt(q);
    if (n % p !== 0n) continue;
    let exponent = 0;
    do { n /= p; exponent++; } while (n % p === 0n);
    out.push([q, exponent]);
    if (n === 1n) break;
  }
  if (n > 1n && n <= largestSinglePrime) {
    if (largestSinglePrime >= 10000n ** 2n) throw Error('residual primality bound');
    out.push([Number(n), 1]);
    n = 1n;
  }
  return n === 1n ? out : null;
}

function search(plan) {
  const { modulus, residues } = residueClasses(plan.fixed);
  const sievePrimes = primes.filter(p => p <= plan.sieve && !plan.fixed.includes(p));
  const inverses = sievePrimes.map(p => {
    const a = Number(modulus % BigInt(p));
    let inverse = 1;
    while ((a * inverse) % p !== 1) inverse++;
    return inverse;
  });
  let visited = 0, tested = 0, best = null;
  for (const r of residues.slice(plan.firstClass,plan.afterClass)) {
    if (r > plan.limit) continue;
    const length = Number((plan.limit - r) / modulus + 1n);
    const scores = new Uint8Array(length);
    visited += length;
    for (let i = 0; i < sievePrimes.length; i++) {
      const p = sievePrimes[i], residue = Number(r % BigInt(p));
      const first = ((p - residue) * inverses[i]) % p;
      const second = ((p - 1 - residue) * inverses[i]) % p;
      for (let j = first; j < length; j += p) scores[j]++;
      for (let j = second; j < length; j += p) scores[j]++;
    }
    for (let j = 0; j < length; j++) {
      if (scores[j] + plan.fixed.length + 2 < plan.level) continue;
      const m = r + BigInt(j) * modulus;
      if (m < 2n) continue;
      tested++;
      const left = completeFactorization(m, plan.largestSinglePrime), right = completeFactorization(m + 1n, plan.largestSinglePrime);
      if (!left || !right || left.length + right.length !== plan.level) continue;
      if (!best || m < BigInt(best.m)) best = { m: String(m), left, right };
    }
  }
  return { level: plan.level, visited, tested, best };
}
if (require.main === module) {
  for (const plan of plans) console.log(JSON.stringify(search(plan)));
}
module.exports = { primes, search };
