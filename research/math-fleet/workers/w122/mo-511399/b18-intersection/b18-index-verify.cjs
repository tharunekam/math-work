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

function verifyCertificate(cert, expectedSeed) {
  if (String(cert.seed) !== String(expectedSeed)) throw Error('Unexpected Pell seed');
  const [v, z] = cert.seed;
  let modulus = 1n, tests = 0;
  for (const {factor, primes} of cert.records) {
    if (!isPrime(factor) || factor > 4000) throw Error('Invalid index factor');
    const allowed = new Uint8Array(factor).fill(1);
    for (const prime of primes) {
      if (prime > 180000 || !isPrime(prime) || prime === 2) throw Error('Invalid residue prime');
      const step = power([3, 2], 48n*modulus, prime);
      const squares = residueTable(prime);
      let point = [v % prime, z % prime];
      for (let j = 0; j < factor; j++) {
        const value = (321 + 20*point[1]) % prime;
        if (!squares[value]) allowed[j] = 0;
        point = multiply(point, step, prime);
      }
      if (point[0] !== v % prime || point[1] !== z % prime) throw Error('Sequence has not closed');
      tests++;
    }
    if (allowed[0] !== 1 || allowed.slice(1).some(Boolean)) throw Error('Nonzero class survived');
    modulus *= BigInt(factor);
  }
  if (modulus.toString() !== cert.M || modulus <= 10n**173n) throw Error('Insufficient modulus');
  return {seed:cert.seed, factors:cert.records.length, tests, digits:modulus.toString().length};
}

function verify(certs) {
  if (certs.length !== 2) throw Error('Expected both seeds');
  if (3n**39n * 4n**90n * 10n**72n * 28n**7n * 26n >= 10n**157n) throw Error('Height bound');
  return [verifyCertificate(certs[0], [47,32]), verifyCertificate(certs[1], [16337,11552])];
}

module.exports = {verify};
if (require.main === module) {
  console.log(verify(require('./b18-index-certificate.json')));
}
