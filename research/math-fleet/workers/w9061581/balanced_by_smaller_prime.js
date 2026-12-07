"use strict";

function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

// All products in this function are below Number.MAX_SAFE_INTEGER.
function powerMod(base, exponent, modulus) {
  let result = 1;
  for (; exponent > 0; exponent = Math.floor(exponent / 2)) {
    if (exponent % 2) result = result * base % modulus;
    base = base * base % modulus;
  }
  return result;
}

function widePowerMod(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent & 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent >>= 1n;
  }
  return result;
}

function distinctFactors(n, smallest) {
  const result = [];
  while (n > 1) {
    const p = smallest[n];
    result.push(p);
    do { n /= p; } while (n % p === 0);
  }
  return result;
}

function orderPrime(base, p, factors) {
  let order = p - 1;
  for (const f of factors) {
    while (order % f === 0 && powerMod(base, order / f, p) === 1) order /= f;
  }
  return order;
}

function isPowerOfTwo(x) {
  return (x & (x - 1)) === 0;
}

function possibleExponents(p, g, d) {
  if (isPowerOfTwo(g)) {
    if (d < 2 || !isPowerOfTwo(d)) return [];
    const h = d / 2 - (g.toString(2).length - 1);
    return h >= 1 && h < g ? [h] : [];
  }
  const bound = Math.floor(Math.sqrt(g * g.toString(2).length));
  let first = d;
  if (g < p - 1) {
    const target = p - powerMod(g, p - 2, p);
    let remainder = 1;
    for (first = 1; first <= Math.min(d, bound); first++) {
      remainder = (2 * remainder) % p;
      if (remainder === target) break;
    }
    if (first > Math.min(d, bound)) return [];
  }
  const result = [];
  for (let h = first; h <= bound; h += d) result.push(h);
  return result;
}

function check(limit, print) {
  if (limit * limit > Number.MAX_SAFE_INTEGER || limit >= 2 ** 30) {
    throw Error("Range exceeds exact small-integer arithmetic.");
  }
  const smallest = new Int32Array(limit + 1);
  for (let p = 2; p <= limit; p++) {
    if (smallest[p] !== 0) continue;
    for (let i = p; i <= limit; i += p) if (!smallest[i]) smallest[i] = p;
  }
  let primes = 0, pairs = 0, checked = 0;
  const binary = [], both = [];
  for (let p = 3; p <= limit; p += 2) {
    if (smallest[p] !== p || p === 5) continue;
    primes++;
    const factors = distinctFactors(p - 1, smallest);
    const d = orderPrime(2, p, factors);
    const t = orderPrime(10, p, factors);
    const common = d / gcd(d, t) * t;
    for (let g = common; g <= p - 1; g += common) {
      if ((p - 1) % g !== 0) continue;
      pairs++;
      for (const h of possibleExponents(p, g, d)) {
        const n = (BigInt(g) << BigInt(h)) + 1n;
        const prime = BigInt(p), index = BigInt(g);
        if (n % prime !== 0n || n <= prime * prime) continue;
        const q = n / prime;
        if ((q - 1n) % index !== 0n) continue;
        const remainder = Number((q - 1n) % BigInt(p - 1));
        if (gcd(p - 1, remainder) !== g) continue;
        checked++;
        if (((1n << index) - 1n) % n !== 0n) continue;
        const residue = widePowerMod(10n, index, n);
        const row = [p, q, g, h, n, residue].map(String).join(" ");
        binary.push(row);
        if (residue === 1n) both.push(row);
      }
    }
  }
  print("Smaller prime upper bound: " + limit);
  print("Odd primes other than 5: " + primes);
  print("Order-compatible pairs (p,g): " + pairs);
  print("Products passing size, congruence and gcd checks: " + checked);
  print("Binary survivors (p, q, g, h, n, 10^g mod n): " + binary.length);
  for (const x of binary) print(x);
  print("Simultaneous survivors: " + both.length);
  for (const x of both) print(x);
}

if (typeof module !== "undefined" && require.main === module) {
  check(Number(process.argv[2] || 10000000), console.log);
}
