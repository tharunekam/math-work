"use strict";

function combinations(values, h, callback) {
  const row = [];
  function visit(first, sum) {
    if (row.length === h) { callback(sum, row); return; }
    for (let j = first; j < values.length; j++) {
      row.push(values[j]);
      visit(j, sum + values[j]);
      row.pop();
    }
  }
  visit(0, 0);
}

function ordinary(values, h) {
  const sums = new Set();
  let good = true;
  combinations(values, h, s => {
    if (sums.has(s)) good = false;
    else sums.add(s);
  });
  return good;
}

function symmetric(values, h, includeZero) {
  const signed = values.map(x => -x).concat(includeZero ? [0] : [], values);
  const seen = new Map();
  let good = true;
  combinations(signed, h, (s, row) => {
    const core = new Map();
    let zeros = 0;
    for (const x of row) {
      if (x === 0) { zeros++; continue; }
      core.set(Math.abs(x), (core.get(Math.abs(x)) || 0) + Math.sign(x));
    }
    const key = [zeros % 2, ...Array.from(core).filter(entry => entry[1] !== 0)
      .sort((a, b) => a[0] - b[0]).flat()].join(",");
    if (seen.has(s) && seen.get(s) !== key) good = false;
    else seen.set(s, key);
  });
  return good;
}

function gcd(a, b) { return b === 0 ? a : gcd(b, a % b); }

function audit() {
  const out = [];
  for (const h of [2, 3, 4]) {
    const inputs = [];
    for (let mask = 0; mask < 128; mask++) {
      const a = Array.from({length: 7}, (_, i) => i + 1).filter(x => mask & (1 << (x - 1)));
      if (ordinary(a, h)) inputs.push(a);
    }
    let positiveTests = 0, sharpTwoPointTests = 0, withZeroTests = 0;
    for (let m = 1; m <= 9; m++) {
      for (let r = 0; r < m; r++) {
        for (const zero of [false, true]) {
          const q = m / gcd(m, (zero ? 1 : 2) * r);
          const threshold = zero ? 2 * h - 1 : h;
          if (q >= threshold) {
            for (const a of inputs) {
              const values = a.map(x => m * x + r);
              if (!symmetric(values, h, zero)) throw new Error("failed positive direction");
              positiveTests++;
              if (zero) withZeroTests++;
            }
          } else {
            const cap = zero ? 2 * h - 2 : h - 1;
            const multiple = q * Math.floor(cap / q);
            const ratio = 1 + (zero ? 1 : 2) * multiple;
            const u = m + r;
            const second = (ratio * u - r) / m;
            if (!Number.isInteger(second) || ratio <= h || ratio > 2 * h - 1 ||
                !ordinary([1, second], h) || symmetric([u, ratio * u], h, zero)) {
              throw new Error("failed sharp counterexample");
            }
            sharpTwoPointTests++;
          }
        }
      }
    }
    out.push({h, trueInputs: inputs.length, positiveTests, withZeroTests, sharpTwoPointTests});
  }
  return out;
}

if (typeof require !== "undefined" && require.main === module) console.log(JSON.stringify(audit(), null, 2));
