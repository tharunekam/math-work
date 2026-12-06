'use strict';

// Independent left-to-right binary powering. Exponent and modulus have no size cap.
function power(base, exponent, modulus) {
  let value = 1n;
  for (const bit of exponent.toString(2)) {
    value = value * value % modulus;
    if (bit === '1') value = value * base % modulus;
  }
  return value;
}

function gcd(left, right) {
  while (right !== 0n) [left, right] = [right, left % right];
  return left < 0n ? -left : left;
}

function verifySmooth() {
  const basis = [2n, 3n, 5n, 7n, 11n];
  const bound = 10n ** 16n;
  const values = [1n];
  for (const prime of basis) {
    const oldLength = values.length;
    for (let i = 0; i < oldLength; ++i) {
      for (let v = prime * values[i]; v <= bound; v *= prime) values.push(v);
    }
  }
  const primes = [];
  let tested = 0;
  for (const k of values) {
    if (k <= 200000000000n) continue;
    ++tested;
    const e = k ** 4n, n = e + 1n;
    if (power(3n, e, n) !== 1n) continue;
    // e is completely factored. For each q|e a witness has order divisible by q^v_q(e).
    // Their least common multiple is e and divides phi(n). Hence n must be prime.
    const witnesses = [];
    for (const q of basis.filter(q => k % q === 0n)) {
      let a = 2n;
      while (a <= 80n &&
             !(power(a, e, n) === 1n && gcd(power(a, e / q, n) - 1n, n) === 1n)) ++a;
      if (a > 80n) throw new Error('Uncertified hit: ' + k);
      witnesses.push(q + ':' + a);
    }
    primes.push(k + ' ' + witnesses.join(' '));
  }
  primes.sort((u,v) => { const a=BigInt(u.split(' ')[0]), b=BigInt(v.split(' ')[0]); return a<b?-1:a>b?1:0; });
  return {tested, primes};
}

// No factor prefilter, congruence shortcut, or primality tests in this independent scan.
function verifyPowers(first, last, bits) {
  const cap = (1n << BigInt(bits)) - 1n;
  let tested = 0;
  const hits = [];
  // Powers are formed from scratch by exponent, rather than stepping k by seed^2.
  for (let exponent = 3; 2n ** BigInt(exponent) <= cap; exponent += 2) {
    for (let seed = first; seed <= last; ++seed) {
      const k = BigInt(seed) ** BigInt(exponent);
      if (k > cap) break;
      if (k <= 200000000000n) continue;
      ++tested;
      const e = k ** 4n;
      if (power(3n, e, e + 1n) === 1n) hits.push([seed,exponent,k.toString()]);
    }
  }
  return {first,last,bits,tested,hits};
}

if (require.main === module) {
  const fs = require('node:fs');
  const r = verifySmooth();
  console.log(JSON.stringify({smooth:r.tested, prime:r.primes.length}));
  if (process.argv[2]) {
    const expected = fs.readFileSync(process.argv[2], 'utf8');
    if (r.primes.join('\n') + '\n' !== expected) throw new Error('Prime list mismatch');
  }
  for (const box of [[2,5000,160],[2,32,400],[33,330,260]])
    console.log(JSON.stringify(verifyPowers(...box)));
}
