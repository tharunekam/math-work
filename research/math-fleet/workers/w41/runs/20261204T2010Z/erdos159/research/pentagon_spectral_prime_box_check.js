// Run with node pentagon_spectral_prime_box_check.js
"use strict";

const primes = [101, 211, 509, 1009, 4001, 10007, 65537];

function check(condition, message) {
  if (!condition) throw new Error(message);
}

function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

function inspect(p) {
  for (let d = 2; d * d <= p; d++) check(p % d !== 0, "not prime");
  const L = Math.floor(Math.sqrt(p) / 3);
  check(3 * L * L < p, "box too large");
  const chi = new Int8Array(p).fill(-1);
  chi[0] = 0;
  for (let i = 1; i < p; i++) chi[(i * i) % p] = 1;
  const inverse = new Int32Array(L + 1);
  inverse[1] = 1;
  for (let i = 2; i <= L; i++) {
    inverse[i] = p - (Math.floor(p / i) * inverse[p % i]) % p;
    check((i * inverse[i]) % p === 1, "bad inverse");
  }
  const hist = new Map();
  for (let x = 1; x <= L; x++) {
    for (let y = 1; y <= L; y++) {
      const delta = x * x - y * y;
      hist.set(delta, (hist.get(delta) || 0) + 1);
    }
  }
  const energy = [...hist.values()].reduce((a, v) => a + v * v, 0);
  const energyUpper = L * L * (1 + 16 * (1 + Math.ceil(Math.log2(2 * L))));
  check(energy <= energyUpper, "energy bound failed");

  const projective = new Set();
  const primitiveByType = [0, 0];
  const small = L <= 10;
  const littlePoints = [];
  let sum = 0;
  for (let x = 1; x <= L; x++) {
    for (let y = 1; y <= L; y++) {
      const g = gcd(x, y);
      for (let z = 1; z <= L; z++) {
        const norm = x * x + y * y + z * z;
        const sign = chi[norm];
        check(sign === -1 || sign === 1, "isotropic box entry");
        sum += sign;
        if (gcd(g, z) !== 1) continue;
        const xx = (x * inverse[z]) % p;
        const yy = (y * inverse[z]) % p;
        const key = xx * p + yy;
        check(!projective.has(key), "duplicate primitive projective point");
        projective.add(key);
        primitiveByType[(sign + 1) / 2]++;
        if (small) littlePoints.push([x, y, z]);
      }
    }
  }
  let directDotChecks = 0;
  for (let i = 0; i < littlePoints.length; i++) {
    const u = littlePoints[i];
    for (let j = 0; j < i; j++) {
      const v = littlePoints[j];
      check((u[0]*v[0] + u[1]*v[1] + u[2]*v[2]) % p !== 0, "orthogonal box pair");
      directDotChecks++;
    }
  }
  const triples = L ** 3;
  check(BigInt(sum) ** 2n <= BigInt(p) * BigInt(L) * BigInt(energy), "character bound failed");
  check(4 * (triples - projective.size) <= triples, "gcd union bound failed");
  for (const count of primitiveByType) {
    check(4 * count >= triples - 2 * Math.abs(sum), "orbit size comparison failed");
  }
  return {p, L, triples, energy, characterSum:sum, primitiveNonsquare:primitiveByType[0],
    primitiveSquare:primitiveByType[1], projectiveDistinct:projective.size, directDotChecks};
}

console.log(JSON.stringify(primes.map(inspect), null, 2));
