"use strict";

const implementation = process.argv.includes("--mitm") ? "./one-shell-mitm.js" : "./one-shell.js";
const { shell } = require(implementation);

function verify(H, a, b, numerator, denominator) {
  const primes = [];
  for (let p = 2; p <= 2 * H; p++) {
    if (Array.from({ length: Math.floor(Math.sqrt(p)) - 1 }, (_, k) => k + 2)
      .every(q => p % q !== 0)) primes.push(BigInt(p));
  }
  const commonDenominator = primes.reduce((n, p) => n * p, 1n);
  const weights = [0n, 0n];
  const counts = [0n, 0n];
  const scale = BigInt(H);
  for (let mask = 0; mask < 2 ** primes.length; mask++) {
    let m = 1n;
    let totient = 1n;
    let largest = 1n;
    for (let i = 0; i < primes.length; i++) {
      if (Math.floor(mask / 2 ** i) % 2 === 0) continue;
      m *= primes[i];
      totient *= primes[i] - 1n;
      largest = primes[i];
    }
    const e = b * totient - a * m;
    if (e === 0n) continue;
    const side = e > 0n ? 0 : 1;
    const magnitude = e > 0n ? e : -e;
    if (scale * magnitude < b * m && b * m <= 2n * scale * magnitude &&
        largest ** denominator * magnitude ** numerator <= (b * m) ** numerator) {
      weights[side] += commonDenominator / m;
      counts[side]++;
    }
  }
  const actual = shell(H, a, b, numerator, denominator);
  for (const [i, name] of ["positive", "negative"].entries()) {
    const row = actual[name];
    if (BigInt(row.count) !== counts[i] ||
        BigInt(row.sum_numerator) * commonDenominator !== weights[i] * BigInt(row.sum_denominator)) {
      throw new Error("Exact comparison failed for " + [a, b, H, name].join("/"));
    }
  }
}

for (const [a, b] of [[3n, 4n], [5n, 8n], [2n, 3n], [1n, 2n]]) {
  for (const H of [4, 8, 12, 16]) {
    for (const [n, d] of [[1n, 1n], [3n, 4n], [7n, 10n], [1n, 2n]]) {
      verify(H, a, b, n, d);
    }
  }
}
console.log("All 64 exhaustive two-sided counts and rational comparisons passed.");

const prior = require("./one-shell-3-4.json").samples;
for (const p of prior) {
  const q = shell(p.H, 3n, 4n);
  for (const sign of ["positive", "negative"]) {
    for (const key of ["count", "sum_numerator", "sum_denominator"]) {
      if (p[sign][key] !== q[sign][key]) throw new Error("Prior exact result changed.");
    }
    if (Math.abs(p[sign].H_times_sum_over_log_H - q[sign].H_times_sum_over_log_H) > 1e-14) {
      throw new Error("Prior displayed approximation changed.");
    }
  }
}
console.log("All 10 previous exact linear-cutoff samples are preserved.");
