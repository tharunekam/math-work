"use strict";

function primeFactors(n, smallest) {
  const factors = [];
  while (n > 1) {
    const p = smallest[n];
    factors.push(p);
    do { n /= p; } while (n % p === 0);
  }
  return factors;
}

function powerMod(b, e, modulus) {
  let value = 1;
  while (e > 0) {
    if (e % 2) value = value * b % modulus;
    b = b * b % modulus;
    e = Math.floor(e / 2);
  }
  return value;
}

function order(base, modulus, smallest) {
  if (modulus === 1) return 1;
  let phi = modulus;
  for (const p of primeFactors(modulus, smallest)) phi = phi / p * (p - 1);
  let d = phi;
  for (const p of primeFactors(phi, smallest)) {
    while (d % p === 0 && powerMod(base, d / p, modulus) === 1) d /= p;
  }
  return d;
}

function squareMersenne(value, modulus, exponent) {
  const z = value * value;
  const folded = (z & modulus) + (z >> exponent);
  return folded >= modulus ? folded - modulus : folded;
}

function check(bound, factorLimit, print) {
  if (bound > factorLimit || factorLimit * factorLimit > Number.MAX_SAFE_INTEGER) {
    throw Error("The exponent and prime bounds exceed this sieve's exact arithmetic range.");
  }
  const smallest = new Int32Array(factorLimit + 1);
  for (let p = 2; p <= factorLimit; p++) {
    if (smallest[p]) continue;
    for (let j = p; j <= factorLimit; j += p) if (!smallest[j]) smallest[j] = p;
  }
  const witness = new Int32Array(bound + 1);
  let sieved = 0;
  for (let q = 3; q <= factorLimit; q += 2) {
    if (smallest[q] !== q) continue;
    const d = order(2, q, smallest);
    if (d > bound) continue;
    const t = q === 5 ? 0 : order(10, q, smallest);
    const unconditional = t % 4 === 0;
    const h = unconditional ? 1 : order(2, t / (t & -t), smallest);
    for (let e = d; e <= bound; e += d) {
      if (!witness[e] && (unconditional || (e - 1) % h !== 0)) {
        witness[e] = q;
        sieved++;
      }
    }
  }
  let direct = 0;
  const prime = [];
  for (let e = 2; e <= bound; e++) {
    if (witness[e]) continue;
    const exponent = BigInt(e);
    const n = (1n << exponent) - 1n;
    let value = 10n % n;
    for (let j = 0; j < e; j++) value = squareMersenne(value, n, exponent);
    direct++;
    if (value !== 100n % n) continue;
    if (smallest[e] !== e) throw Error("Composite exponent passes base 10: " + e);
    if (e > 2) {
      value = 4n;
      for (let j = 0; j < e - 2; j++) {
        value = squareMersenne(value, n, exponent) - 2n;
        if (value < 0n) value += n;
      }
      if (value !== 0n) throw Error("Composite Mersenne number passes base 10: " + e);
    }
    prime.push(e);
  }
  print("Exponent range: 2 through " + bound);
  print("Trial prime factor bound: " + factorLimit);
  print("Excluded by divisor congruences: " + sieved);
  print("Direct base-10 residue tests: " + direct);
  print("Prime exponents whose Mersenne numbers pass: " + prime.join(" "));
  print("Every passing modulus was certified prime.");
}

if (typeof module !== "undefined" && require.main === module) {
  check(Number(process.argv[2] || 16384), Number(process.argv[3] || 1000000), console.log);
}
