"use strict";

const { primesThrough, gcd, toDecimal } = require("./one-shell.js");

// Split the support and query exact sorted Euler ratios from the smaller half.
function shell(scale, a, b, exponentNumerator = 1n, exponentDenominator = 1n) {
  if (exponentNumerator <= 0n || exponentNumerator > exponentDenominator) {
    throw new Error("The rational prime exponent must be in (0,1].");
  }
  const h = BigInt(scale);
  const maxPower = (2n * h) ** exponentNumerator;
  const primes = primesThrough(2 * scale).filter(p => p ** exponentDenominator <= maxPower);
  const primorial = primes.reduce((n, p) => n * p, 1n);
  const split = Math.ceil(primes.length / 2);
  const smallProduct = primes.slice(0, split).reduce((n, p) => n * p, 1n);
  const rows = [{ numerator: 1n, denominator: 1n, largest: 1n }];
  for (const p of primes.slice(0, split)) {
    const count = rows.length;
    for (let i = 0; i < count; i++) {
      const r = rows[i];
      rows.push({ numerator: r.numerator * (p - 1n), denominator: r.denominator * p, largest: p });
    }
  }
  function compareRatios(x, y) {
    const left = x.numerator * y.denominator;
    const right = y.numerator * x.denominator;
    return left < right ? -1 : left > right ? 1 : 0;
  }
  for (const row of rows) row.approximation = toDecimal(row.numerator, row.denominator);
  rows.sort((x, y) => x.approximation - y.approximation || compareRatios(x, y));
  for (let i = 1; i < rows.length; i++) {
    if (compareRatios(rows[i - 1], rows[i]) > 0) {
      rows.sort(compareRatios);
      break;
    }
  }
  const centre = toDecimal(a, b);
  const prefix = [0n];
  for (const r of rows) prefix.push(prefix[prefix.length - 1] + smallProduct / r.denominator);
  const weights = [0n, 0n];
  const counts = [0n, 0n];

  for (const r of rows) {
    const e = b * r.numerator - a * r.denominator;
    if (e === 0n) continue;
    const side = e > 0n ? 0 : 1;
    const error = e > 0n ? e : -e;
    const bd = b * r.denominator;
    if (h * error < bd && bd <= 2n * h * error &&
        r.largest ** exponentDenominator * error ** exponentNumerator <= bd ** exponentNumerator) {
      weights[side] += primorial / r.denominator;
      counts[side]++;
    }
  }

  let largeProduct = 1n;
  const largeRows = [{ numerator: 1n, denominator: 1n }];
  for (let top = split; top < primes.length; top++) {
    const p = primes[top];
    const primePower = p ** exponentDenominator;
    const clipped = primePower > h ** exponentNumerator;
    const upperDistance = Math.min(1 / scale, Number(p) ** (-Number(exponentDenominator) / Number(exponentNumerator)));
    const globalWeight = primorial / (p * smallProduct * largeProduct);
    for (const left of largeRows) {
      const numerator = (p - 1n) * left.numerator;
      const denominator = p * left.denominator;
      const weight = globalWeight * (largeProduct / left.denominator);

      for (let side = 0; side < 2; side++) {
        const boundaryRatios = side === 0
          ? [centre + 1 / (2 * scale), centre + upperDistance]
          : [centre - upperDistance, centre - 1 / (2 * scale)];
        const fixedRatio = toDecimal(numerator, denominator);

        function position(index) {
          const right = rows[index];
          const den = denominator * right.denominator;
          const bd = b * den;
          const delta = b * numerator * right.numerator - a * den;
          const error = side === 0 ? delta : -delta;
          let value = 0;
          if (2n * h * error < bd) value = -1;
          else if (h * error >= bd ||
              (clipped && primePower * error ** exponentNumerator > bd ** exponentNumerator)) {
            value = 1;
          }
          return side === 0 ? value : -value;
        }

        function boundary(threshold) {
          const approximation = boundaryRatios[threshold] / fixedRatio;
          let low = 0;
          let high = rows.length;
          while (low < high) {
            const middle = Math.floor((low + high) / 2);
            if (rows[middle].approximation < approximation) low = middle + 1;
            else high = middle;
          }
          // Floating point chooses a starting index. Exact monotone tests locate
          // and certify each boundary, including equality and empty intervals.
          while (low > 0 && position(low - 1) >= threshold) low--;
          while (low < rows.length && position(low) < threshold) low++;
          return low;
        }
        const start = boundary(0);
        const end = boundary(1);
        if (end < start) throw new Error("Signed interval endpoints were reversed.");
        counts[side] += BigInt(end - start);
        weights[side] += weight * (prefix[end] - prefix[start]);
      }
    }
    const count = largeRows.length;
    if (top + 1 < primes.length) {
      for (let i = 0; i < count; i++) {
        const r = largeRows[i];
        largeRows.push({ numerator: r.numerator * (p - 1n), denominator: r.denominator * p });
      }
      largeProduct *= p;
    }
  }

  const result = { H: scale, centre: [String(a), String(b)], primes: primes.length };
  if (exponentNumerator !== 1n || exponentDenominator !== 1n) {
    result.prime_exponent = [String(exponentNumerator), String(exponentDenominator)];
  }
  for (const [side, name] of ["positive", "negative"].entries()) {
    const common = gcd(weights[side], primorial);
    result[name] = {
      count: String(counts[side]),
      sum_numerator: String(weights[side] / common),
      sum_denominator: String(primorial / common),
      H_times_sum_over_log_H: scale / Math.log(scale) * toDecimal(weights[side], primorial)
    };
  }
  return result;
}

module.exports = { shell };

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
    throw new Error("Usage: node one-shell-mitm.js [--exponent n/d] <positive numerator> <larger denominator> <H≥2> ...");
  }
  for (const h of scales) console.log(JSON.stringify(shell(Number(h), BigInt(a), BigInt(b), ...exponent)));
}
