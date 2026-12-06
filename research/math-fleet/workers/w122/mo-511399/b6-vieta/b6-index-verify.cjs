'use strict';

function multiply(left, right, prime) {
  const [x, y] = left;
  const [u, v] = right;
  return [(x*u + 2*y*v) % prime, (x*v + y*u) % prime];
}

function power(unit, exponent, prime) {
  let out = [1, 0];
  while (exponent > 0n) {
    if (exponent % 2n === 1n) out = multiply(out, unit, prime);
    unit = multiply(unit, unit, prime);
    exponent /= 2n;
  }
  return out;
}

function isPrime(n) {
  if (!Number.isInteger(n) || n < 2) return false;
  for (let d = 2; d*d <= n; d++) if (n % d === 0) return false;
  return true;
}

function residueTable(prime) {
  const result = new Uint8Array(prime);
  for (let t = 0; t <= (prime - 1)/2; t++) result[t*t % prime] = 1;
  return result;
}

function verify(cert) {
  let modulus = 1n, live = [0n], tests = 0;
  for (const {factor, primes} of cert.records) {
    if (!isPrime(factor) || factor > 4000) throw Error('Invalid index factor');
    const quotient = BigInt(factor);
    const allowed = live.map(() => new Uint8Array(factor).fill(1));
    for (const prime of primes) {
      if (!isPrime(prime) || prime > 180000 || prime === 2) throw Error('Invalid test prime');
      const squares = residueTable(prime);
      const step = power([3, 2], 8n*modulus, prime);
      for (let i = 0; i < live.length; i++) {
        const start = power([3, 2], 1n + 8n*live[i], prime);
        let point = start;
        for (let j = 0; j < factor; j++) {
          if (!squares[(41 + 20*point[1]) % prime]) allowed[i][j] = 0;
          point = multiply(point, step, prime);
        }
        if (String(start) !== String(point)) throw Error('Period did not close');
      }
      tests++;
    }
    const next = [];
    for (let i = 0; i < live.length; i++) {
      for (let j = 0; j < factor; j++) if (allowed[i][j]) next.push(live[i] + BigInt(j)*modulus);
    }
    modulus *= quotient;
    live = next;
  }
  if (modulus.toString() !== cert.M || modulus <= 10n**126n) throw Error('Insufficient modulus');
  if (live.length !== 2 || !live.includes(0n) || !live.includes((modulus - 1n)/4n)
      || modulus % 4n !== 1n) throw Error('Unexpected final residue classes');
  if (3n**39n * 4n**90n * 10n**24n * 10n**7n * 21n >= 10n**106n) throw Error('Height bound');
  return {rows:cert.records.length, tests, modulus:String(modulus), remaining:live.map(String)};
}
module.exports = {verify};
if (require.main === module) {
  console.log(verify(require('./b6-index-certificate.json')));
}
