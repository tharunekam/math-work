// Node.js, no external packages. Input precision is an integer from 2 to 24.
"use strict";
function pairDensity(maximum) {
  if (!Number.isInteger(maximum) || maximum < 2 || maximum > 24) {
    throw new Error("Choose a precision from 2 to 24 to keep the integer counters exact.");
  }
  const unresolved = Array(maximum + 1).fill(0);
  const regular = Array(maximum + 1).fill(0);
  function rootCountAtThree(x) {
    let count = 0;
    for (let root = 0; root < 125; root++) {
      if ((root * root - 8 * x - 1) % 125 === 0) count++;
    }
    return count;
  }
  function extend(k, digit, quotient, weight) {
    unresolved[k] += weight;
    if (k === maximum) return;
    const shift = 8 * 2 ** k;
    for (let next = 0; next <= 9; next++) {
      const value = quotient + shift * Math.abs(next - digit);
      const residue = value % 5;
      if (residue === 0) {
        extend(k + 1, next, value / 5, weight);
      } else if (k % 2 === 0 && (residue === 1 || residue === 4)) {
        // All descendants now have stabilized output multiplicity 2*5^(k/2).
        regular[k + 1] += weight;
      }
    }
  }
  let settledAtTwo = 0;
  for (let x = 0; x < 1000; x++) {
    const digits = [x % 10, Math.floor(x / 10) % 10, Math.floor(x / 100)];
    const y = Math.abs(digits[0] - digits[1]) + 10 * Math.abs(digits[1] - digits[2]);
    const weight = rootCountAtThree(x);
    if (weight === 0) continue;
    if ((8 * y + 1) % 25 === 0) {
      if ((8 * x + 1) % 125 === 0) throw new Error("Unexpected joint singularity.");
      extend(2, digits[2], (8 * y + 1) / 25, weight);
    } else {
      for (let root = 0; root < 25; root++) {
        if ((root * root - 8 * y - 1) % 25 === 0) settledAtTwo += weight;
      }
    }
  }
  // A lower bound counts only the output regular part. The upper bound also
  // counts the largest possible contribution of unresolved prefixes at all depths.
  const rows = [];
  let lowerNumerator = BigInt(settledAtTwo);
  for (let k = 2; k <= maximum; k++) {
    if (k > 2) {
      lowerNumerator *= 10n;
      if (k % 2 === 1) lowerNumerator += BigInt(regular[k]) * 2n * 5n ** BigInt((k - 1) / 2);
    }
    if (!Number.isSafeInteger(regular[k]) || !Number.isSafeInteger(unresolved[k])) {
      throw new Error("Counter exceeds the exact integer range.");
    }
    const denominator = 10n ** BigInt(k + 1);
    const singular = BigInt(unresolved[k]);
    const normalized = lowerNumerator + singular * 5n ** BigInt(Math.floor(k / 2));
    // First possible regular valuation is k when k is even, k+1 otherwise.
    // After two digits, the weighted survival fraction is at most 9/100,
    // while the regular-root factor increases by 5. Sum the series of ratio 9/20.
    const tailOver11 = k % 2 === 0
      ? 40n * 5n ** BigInt(k / 2) * singular
      : 12n * 5n ** BigInt((k + 1) / 2) * singular;
    rows.push({
      precision: k,
      collisionNumerator: String(normalized),
      denominator: String(denominator),
      singularWeight: String(singular),
      limitLowerNumerator: String(11n * lowerNumerator),
      limitUpperNumerator: String(11n * lowerNumerator + tailOver11),
      limitDenominator: String(11n * denominator)
    });
  }
  return rows;
}
console.log(JSON.stringify(pairDensity(Number(process.argv[2] || 16)), null, 2));
