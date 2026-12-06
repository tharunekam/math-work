"use strict";

function verifyDegreeDensity() {
  const weights = [45, 36, 20];
  const exponents = 8;
  const rootOrders = [2, 5, 7, 11, 13, 17, 19, 23, 25, 31, 127, 1001];
  const mod = (n, p) => ((n % p) + p) % p;
  function inverse3(b, modulus) {
    let inv = 1;
    while (b * inv % 3 !== 1) inv++;
    for (let precision = 3; precision < modulus; precision *= 3) {
      while (b * inv % (3 * precision) !== 1) inv += precision;
    }
    return inv;
  }
  function nonzeroLucasPrefix(m, t, length) {
    for (let i = 0; i < length; i++) {
      if (m % 3 > t % 3) return false;
      m = Math.floor(m / 3);
      t = Math.floor(t / 3);
    }
    return true;
  }
  const reports = [];
  let multisetTests = 0, membershipTests = 0;
  for (const b of rootOrders) {
    const branches = [];
    for (const offset of [0, -1]) {
      let prefixes = [1, 2];
      const weighted = [56];
      for (let j = 0; j < exponents; j++) {
        const place = 3 ** (j + 1), inv = inverse3(b, place);
        const next = [];
        for (const m of prefixes) {
          const r = Math.floor(m / (place / 3)) % 3;
          const s = 2 * m * b % 3 === 1 ? 1 : -1;
          const childDigits = [];
          for (let digit = 0; digit < 3; digit++) {
            const child = m + place * digit;
            const upper = mod(((2 * child * b - s) / 3) * inv + offset, place);
            const survives = nonzeroLucasPrefix(child, upper, j + 1);
            membershipTests++;
            if (survives) {
              childDigits.push(digit);
              next.push(child);
            }
          }
          const childWeight = childDigits.reduce((sum, d) => sum + weights[d], 0);
          if (childDigits.length !== 3 - r || 4 * childWeight > 9 * weights[r]) {
            throw Error(JSON.stringify({b, offset, j, m, childDigits}));
          }
          multisetTests++;
        }
        prefixes = next;
        const totalWeight = next.reduce((sum, m) => sum + weights[Math.floor(m / place)], 0);
        if (totalWeight * 4 > weighted.at(-1) * 9) throw Error("weight growth");
        weighted.push(totalWeight);
      }
      branches.push({offset, survivors_after_eight_digits: prefixes.length,
        weight_after_eight_digits: weighted.at(-1)});
    }
    reports.push({root_order: b, branches});
  }
  for (let length = 1; length <= exponents; length++) {
    const modulus = 3 ** (length + 1);
    const order = 2 * modulus / 3;
    let value = 1;
    const units = new Set();
    for (let i = 0; i < order; i++) {
      units.add(value);
      value = 2 * value % modulus;
    }
    if (value !== 1 || units.size !== order) throw Error("period");
  }
  return {weights, digit_depth: exponents, root_orders: rootOrders,
    prefix_transition_tests: multisetTests, individual_continuations_tested: membershipTests,
    periods_verified: exponents, reports};
}

console.log(JSON.stringify(verifyDegreeDensity(), null, 2));
