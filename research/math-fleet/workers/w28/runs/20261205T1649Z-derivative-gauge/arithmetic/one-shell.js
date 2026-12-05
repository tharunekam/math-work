"use strict";

// Exact signed harmonic sums with exact rational-power prime cutoffs.
function primesThrough(limit) {
  const composite = Array(limit + 1).fill(false);
  const primes = [];
  for (let n = 2; n <= limit; n++) {
    if (composite[n]) continue;
    primes.push(BigInt(n));
    for (let k = n * n; k <= limit; k += n) composite[k] = true;
  }
  return primes;
}

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function toDecimal(numerator, denominator) {
  if (numerator === 0n) return 0;
  const a = Math.max(0, numerator.toString(2).length - 53);
  const b = Math.max(0, denominator.toString(2).length - 53);
  return Number(numerator >> BigInt(a)) / Number(denominator >> BigInt(b)) * 2 ** (a - b);
}

function shell(scale, a, b, exponentNumerator = 1n, exponentDenominator = 1n) {
  if (exponentNumerator <= 0n || exponentNumerator > exponentDenominator) {
    throw new Error("The rational prime exponent must be in (0,1].");
  }
  const h = BigInt(scale);
  const minShellPower = h ** exponentNumerator;
  const maxShellPower = (2n * h) ** exponentNumerator;
  const primes = primesThrough(2 * scale).filter(p => p ** exponentDenominator <= maxShellPower);
  const primorial = primes.reduce((acc, p) => acc * p, 1n);
  const totals = { positive: 0n, negative: 0n };
  const counts = { positive: 0n, negative: 0n };

  for (let top = -1; top < primes.length; top++) {
    const p = top < 0 ? 1n : primes[top];
    const primePower = p ** exponentDenominator;
    const clipped = primePower > minShellPower;
    const numerator = top < 0 ? 1n : p - 1n;
    const rest = primes.slice(0, Math.max(0, top));
    const product = Array(rest.length + 1).fill(1n);
    const phi = [...product];
    const plus = [...product];
    for (let i = rest.length - 1; i >= 0; i--) {
      product[i] = rest[i] * product[i + 1];
      phi[i] = (rest[i] - 1n) * phi[i + 1];
      plus[i] = (rest[i] + 1n) * plus[i + 1];
    }
    for (const [key, sign] of [["positive", 1n], ["negative", -1n]]) {
      function classify(num, den) {
        const e = sign * (b * num - a * den);
        const bd = b * den;
        if (2n * h * e < bd) return -1;
        if (h * e >= bd) return 1;
        if (clipped && primePower * e ** exponentNumerator > bd ** exponentNumerator) return 1;
        return 0;
      }
      function visit(i, num, den) {
        const high = classify(num, den);
        const low = classify(num * phi[i], den * product[i]);
        // Classification is monotone in the signed real displacement.
        if (high === low) {
          if (high === 0) {
            totals[key] += primorial / (den * product[i]) * plus[i];
            counts[key] += 1n << BigInt(rest.length - i);
          }
          return;
        }
        const q = rest[i];
        visit(i + 1, num, den);
        visit(i + 1, num * (q - 1n), den * q);
      }
      visit(0, numerator, p);
    }
  }

  const result = { H: scale, centre: [String(a), String(b)], primes: primes.length };
  if (exponentNumerator !== 1n || exponentDenominator !== 1n) {
    result.prime_exponent = [String(exponentNumerator), String(exponentDenominator)];
  }
  for (const key of ["positive", "negative"]) {
    const common = gcd(totals[key], primorial);
    result[key] = {
      count: String(counts[key]),
      sum_numerator: String(totals[key] / common),
      sum_denominator: String(primorial / common),
      H_times_sum_over_log_H: scale / Math.log(scale) * toDecimal(totals[key], primorial)
    };
  }
  return result;
}

if (typeof module !== "undefined") module.exports = { shell, primesThrough, gcd, toDecimal };

if (typeof module !== "undefined" && require.main === module) {
  const args = process.argv.slice(2);
  let exponent = [1n, 1n];
  if (args[0] === "--exponent") {
    if (!/^[1-9][0-9]*\/[1-9][0-9]*$/.test(args[1] ?? "")) {
      throw new Error("The exponent must be a fraction of positive integers.");
    }
    exponent = args[1].split("/").map(BigInt);
    args.splice(0, 2);
  }
  const [a, b, ...scales] = args;
  if (!/^[1-9][0-9]*$/.test(a) || !/^[1-9][0-9]*$/.test(b) || BigInt(a) >= BigInt(b) ||
      scales.length === 0 || scales.some(s => !/^[1-9][0-9]*$/.test(s) || Number(s) < 2 ||
        !Number.isSafeInteger(2 * Number(s)))) {
    throw new Error("Usage: node one-shell.js [--exponent n/d] <positive numerator> <larger denominator> <H≥2> ...");
  }
  for (const h of scales) console.log(JSON.stringify(shell(Number(h), BigInt(a), BigInt(b), ...exponent)));
}
