'use strict';

// Every listed prime has a recursively verified Lucas certificate.
function requireTrue(condition, message) {
  if (!condition) throw new Error(message);
}

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}

function powerMod(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent % 2n === 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent /= 2n;
  }
  return result;
}

function verifyTable(data) {
  const verified = new Set();

  function provePrime(label) {
    if (verified.has(label)) return;
    const prime = BigInt(label);
    const row = data.primeCertificates[label];
    requireTrue(Array.isArray(row), 'Missing certificate for ' + label);
    if (prime === 2n) {
      requireTrue(row[1].length === 0, 'Unexpected factors for 2');
    } else {
      const witness = BigInt(row[0]);
      const factors = row[1].map(BigInt);
      let product = 1n;
      for (const factor of factors) {
        requireTrue(2n <= factor && factor < prime, 'Bad recursive factor');
        provePrime(String(factor));
        product *= factor;
      }
      requireTrue(product === prime - 1n, 'Incomplete p-1 factorization: ' + label);
      requireTrue(powerMod(witness, product, prime) === 1n, 'Bad Lucas power: ' + label);
      for (const factor of new Set(factors)) {
        const residue = powerMod(witness, product / factor, prime);
        requireTrue(gcd(residue - 1n, prime) === 1n, 'Bad Lucas gcd: ' + label);
      }
    }
    verified.add(label);
  }

  for (let g = 2; g < 128; g += 2) {
    const factors = data.decimalFactors[g];
    requireTrue(Array.isArray(factors), 'Missing exponent ' + g);
    let product = 1n;
    for (const factor of factors) {
      provePrime(factor);
      product *= BigInt(factor);
    }
    requireTrue(product === 10n ** BigInt(g) - 1n, 'Incomplete decimal factors: ' + g);
  }
  return verified.size;
}

function orderOfTwo(p, certificates) {
  let order = p - 1n;
  for (const label of new Set(certificates[String(p)][1])) {
    const factor = BigInt(label);
    while (order % factor === 0n && powerMod(2n, order / factor, p) === 1n) {
      order /= factor;
    }
  }
  requireTrue(powerMod(2n, order, p) === 1n, 'Incorrect order');
  return order;
}

function directOddCount(n, order) {
  let value = 1n;
  let count = 0n;
  for (let k = 0n; k < order; k++) {
    if (value % 2n === 1n) count++;
    value = 2n * value % n;
    if (k + 1n < order) requireTrue(value !== 1n, 'Unexpected early return');
  }
  requireTrue(value === 1n, 'Orbit did not close');
  return count;
}

function checkExponents(data) {
  const certificateCount = verifyTable(data);
  const decimalPrimes = new Set(Object.values(data.decimalFactors).flat()).size;
  const totals = { pairs: 0, divisible: 0, withinBounds: 0, balanced: 0,
    direct: 0, solutions: 0 };
  const details = [];
  const orders = new Map();
  function order(p) {
    if (!orders.has(p)) orders.set(p, orderOfTwo(p, data.primeCertificates));
    return orders.get(p);
  }

  for (let gNumber = 2; gNumber < 128; gNumber += 2) {
    const g = BigInt(gNumber);
    const primes = [...new Set(data.decimalFactors[gNumber])].map(BigInt)
      .filter(p => (p - 1n) % g === 0n);
    for (let i = 0; i < primes.length; i++) {
      const p = primes[i];
      for (const q of primes.slice(i + 1)) {
        if (gcd(p - 1n, q - 1n) !== g) continue;
        const n = p * q;
        requireTrue(powerMod(10n, n - 1n, n) === 1n, 'Decimal condition failed');
        totals.pairs++;
        for (let x = 1; x <= 7; x++) {
          const multiplier = 2n ** BigInt(x);
          if (multiplier <= g || (n - 1n) % multiplier !== 0n) continue;
          totals.divisible++;
          const proposed = (n - 1n) / multiplier;
          const d = order(p) / gcd(order(p), order(q)) * order(q);
          if (proposed >= d || 2n * proposed > (p - 1n) * (q - 1n)) continue;
          totals.withinBounds++;
          const balanced = d % 2n === 0n && powerMod(2n, d / 2n, n) === n - 1n;
          let actual;
          if (balanced) {
            totals.balanced++;
            actual = d / 2n;
          } else {
            totals.direct++;
            actual = directOddCount(n, d);
          }
          if (actual === proposed) totals.solutions++;
          details.push([String(n), x, String(proposed), String(d), String(actual),
            balanced ? 'balanced' : 'direct'].join(' '));
        }
      }
    }
  }
  requireTrue(totals.solutions === 0, 'Found a cycle candidate');
  return [`decimal exponents 63, distinct decimal primes ${decimalPrimes}, verified Lucas nodes ${certificateCount}`,
    JSON.stringify(totals), 'n x proposed_c order actual_c method', ...details].join('\n');
}

if (require.main === module) {
  const data = require('./semiprime_ratio_factorizations.json');
  console.log(checkExponents(data));
}
