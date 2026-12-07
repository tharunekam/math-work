"use strict";
const LIMIT = 1000000;
const SCALE = 10n ** 15n;

function modPow(a, e, p) {
  let r = 1;
  while (e > 0) {
    if (e % 2 === 1) r = r * a % p;
    a = a * a % p;
    e = Math.floor(e / 2);
  }
  return r;
}

function sieve(limit) {
  const spf = new Uint32Array(limit + 1), primes = [];
  for (let n = 2; n <= limit; n++) {
    if (spf[n] === 0) { spf[n] = n; primes.push(n); }
    for (const p of primes) {
      if (p > spf[n] || p * n > limit) break;
      spf[p * n] = p;
    }
  }
  return { spf, primes };
}

function valuation(n, q) {
  let v = 0;
  while (n % q === 0) { n /= q; v++; }
  return v;
}

function subgroupOrder(p, spf) {
  let order = p - 1, remaining = p - 1;
  while (remaining > 1) {
    const q = spf[remaining];
    while (remaining % q === 0) remaining /= q;
    while (order % q === 0 && modPow(2, order / q, p) === 1 &&
           modPow(3, order / q, p) === 1) order /= q;
  }
  return order;
}

// The reported cell uses k=i, l=j modulo a common, sufficiently high power of 2.
// The dyadic exponent below is the exponent in R, independent of that cell width.
function cellAllows(p, h, i, j) {
  const exponent = (p - 1) / 2 ** Math.min(h, valuation(p - 1, 2));
  const value = modPow(2, i, p) * modPow(3, j, p) % p;
  return modPow(p - value, exponent, p) === 1;
}

function contribution(p, s, oddExponents) {
  const index = (p - 1) / s, oddOrder = s / 2 ** valuation(s, 2);
  let num = 1n, den = BigInt(oddOrder);
  for (const [q, exponent] of oddExponents) {
    if (oddOrder % q !== 0) continue;
    if (exponent > valuation(index, q)) {
      num *= BigInt(q);
      den *= BigInt(q + 1);
    } else {
      num *= BigInt(q * q);
      den *= BigInt(q * q - 1);
    }
  }
  return [num, den];
}

function bound(primes, spf, spec, cutoff) {
  const { h, i, j, odd } = spec;
  if (h >= 2 && i % 4 === 2 && j % 4 === 0) throw Error("Sophie Germain cell");
  let low = 0n, high = 0n, count = 0;
  for (const p of primes) {
    if (p > cutoff) break;
    if (p <= 3 || !cellAllows(p, h, i, j)) continue;
    const s = subgroupOrder(p, spf);
    const [num, den] = contribution(p, s, odd);
    const oldHigh = high;
    low += SCALE * num / den;
    high += (SCALE * num + den - 1n) / den;
    if (low >= SCALE) {
      if (oldHigh >= SCALE) throw Error("ambiguous rounding before crossing");
      return { prime: p, previousUpper: oldHigh.toString(), eligibleEarlier: count };
    }
    count++;
  }
  if (high >= SCALE) throw Error("ambiguous rounding at cutoff");
  return { through: cutoff, upper: high.toString(), eligible: count };
}

function directFiberTest(primes, spf) {
  // Count every point in a whole odd period for each dyadic character, then
  // compare with the exact (not upper-bound) formula for both fibre types.
  let checks = 0, centered = 0, offCenter = 0;
  const examples = [7, 13, 19, 31, 37, 61, 109, 181, 307];
  for (const p of examples) {
    if (!primes.includes(p)) throw Error("test expects a prime");
    const s = subgroupOrder(p, spf), u = 2 ** Math.max(2, valuation(s, 2));
    const t = s / 2 ** valuation(s, 2);
    if (t % 3 !== 0) continue;
    for (const A of [1, 2, 3, 5, 7]) {
      if (A % p === 0) continue;
      const m = modPow(A, 12, p);
      // Membership in H^3 is exactly exponentiation by s/3, for a cyclic H.
      const originOnFiber = modPow((p - m) % p, s / 3, p) === 1;
      for (let i = 0; i < u; i++) for (let j = 0; j < u; j++) {
        const two = modPow(2, u, p), three = modPow(3, u, p);
        let hits = 0, total = 0, row = m * modPow(2, i, p) % p * modPow(3, j, p) % p;
        for (let x = 0; x < t; x++, row = row * two % p) {
          let z = row;
          for (let y = 0; y < t; y++, z = z * three % p) {
            if ((i + u * x) % 3 === 0 && (j + u * y) % 3 === 0) continue;
            total++;
            if (z === p - 1) hits++;
          }
        }
        const phase = (p - m * modPow(2, i, p) % p * modPow(3, j, p) % p) % p;
        const eligible = modPow(phase, t, p) === 1;
        if (!eligible) {
          if (hits !== 0) throw Error("empty fibre");
          continue;
        }
        const num = originOnFiber ? 3 : 9, den = t * (originOnFiber ? 4 : 8);
        if (hits * den !== total * num) throw Error("fibre formula");
        if (!cellAllows(p, 2, i, j)) throw Error("incorrect dyadic rejection");
        const [bn, bd] = contribution(p, s, [[3, 1]]);
        if (BigInt(hits) * bd > BigInt(total) * bn) throw Error("envelope");
        if (originOnFiber) centered++; else offCenter++;
        checks++;
      }
    }
  }
  if (centered === 0 || offCenter === 0) throw Error("both fibre cases required");
  return { checks, centered, offCenter };
}

function jointFiberTest(spf) {
  // q=3 and q=5 with neither, one, or both influencing H. Periods include
  // omitted q's so that an apparently independent restriction is also tested.
  let cases = 0;
  for (const p of [7, 11, 13, 19, 31, 61, 151, 241]) {
    const s = subgroupOrder(p, spf), u = 2 ** Math.max(2, valuation(s, 2));
    const t = s / 2 ** valuation(s, 2), period = t * (t % 3 === 0 ? 1 : 3) * (t % 5 === 0 ? 1 : 5);
    for (const A of [1, 2]) {
      const m = modPow(A, 60, p);
      const step2 = modPow(2, u, p), step3 = modPow(3, u, p);
      for (let i = 0; i < u; i++) for (let j = 0; j < u; j++) {
        const v = m * modPow(2, i, p) % p * modPow(3, j, p) % p;
        let n = 0, hits = 0, row = v;
        for (let x = 0; x < period; x++, row = row * step2 % p) {
          let z = row;
          for (let y = 0; y < period; y++, z = z * step3 % p) {
            const k = i + u * x, l = j + u * y;
            if ((k % 3 === 0 && l % 3 === 0) || (k % 5 === 0 && l % 5 === 0)) continue;
            n++;
            if (z === p - 1) hits++;
          }
        }
        let num = modPow(p - v, t, p) === 1 ? 1 : 0, den = t;
        for (const q of [3, 5]) if (t % q === 0) {
          const centered = modPow(p - m, s / q, p) === 1;
          num *= centered ? q : q * q;
          den *= centered ? q + 1 : q * q - 1;
        }
        if (hits * den !== n * num) throw Error("joint CRT fibre");
        cases++;
      }
    }
  }
  return cases;
}

function run() {
  const { spf, primes } = sieve(LIMIT);
  const rows = [[1, 0, 1], [2, 0, 1], [3, 1, 6], [4, 2, 6], [5, 4, 24], [6, 4, 8],
                [7, 4, 8], [8, 4, 8]];
  const result = { scale: SCALE.toString(), directTests: directFiberTest(primes, spf), jointTests: jointFiberTest(spf),
    cases: rows.map(([h, i, j]) => ({ R: 3 * 2 ** h, i, j, ...bound(primes, spf, {h, i, j, odd: [[3, 1]]}, LIMIT) })) };
  return result;
}

console.log(JSON.stringify(run(), null, 2));
