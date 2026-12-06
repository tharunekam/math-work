"use strict";

// Usage: node audit-frozen-width.js [seed131-signs.json]
// All fresh multiplicities in a row belong to the same power-series factor.
// A monomial selects at most one of them from that factor. Group these
// monomials by their subset of rows and take the absolute coefficient only
// after multiplying all the complementary frozen factors.
function frozenNorms(rows, frozen, horizon) {
  if (!Number.isSafeInteger(frozen) || !Number.isSafeInteger(horizon)
      || frozen < 0 || horizon < frozen || rows.length !== 9) throw Error("invalid bounds or rows");
  for (let i = 0; i < 9; i++) {
    if (typeof rows[i] !== "string" || !/^[+-]*$/.test(rows[i])
        || rows[i].length < Math.floor(frozen / (i + 1))) throw Error("incomplete frozen prefix");
  }
  const zeros = () => Array(horizon + 1).fill(0n);
  const one = () => { const a = zeros(); a[0] = 1n; return a; };
  const totals = zeros();
  let active = 0;
  for (let mask = 0; mask < 512; mask++) {
    const isFresh = k => Boolean((mask >> (k - 1)) & 1);
    let leastDegree = 0;
    for (let k = 1; k <= 9; k++) {
      if (isFresh(k)) leastDegree += k * (1 + Math.floor(frozen / k));
    }
    if (leastDegree > horizon) continue;
    active++;
    let fixedPart = one();
    let freshCounts = one();
    for (let k = 1; k <= 9; k++) {
      const next = zeros();
      if (isFresh(k)) {
        for (let j = 1 + Math.floor(frozen / k); k * j <= horizon; j++) {
          for (let n = k * j; n <= horizon; n++) next[n] += freshCounts[n - k * j];
        }
        freshCounts = next;
      } else {
        for (let j = 0; k * j <= frozen; j++) {
          const sign = j === 0 || rows[k - 1][j - 1] === "+" ? 1n : -1n;
          for (let n = k * j; n <= horizon; n++) next[n] += sign * fixedPart[n - k * j];
        }
        fixedPart = next;
      }
    }
    for (let d = 0; d <= horizon; d++) {
      if (freshCounts[d] === 0n) continue;
      for (let r = 0; r + d <= horizon; r++) {
        const coefficient = fixedPart[r];
        totals[r + d] += freshCounts[d] * (coefficient < 0n ? -coefficient : coefficient);
      }
    }
  }
  const maximum = totals.reduce((a, b) => a > b ? a : b);
  let width = 2;
  // The smallest disallowed absolute value congruent to 0,+1,-1 modulo M is M-1.
  while ((1n << BigInt(width)) <= maximum + 1n) width++;
  return {frozen, horizon, active_row_subsets: active, maximum_l1: String(maximum),
    degree_of_first_max: totals.indexOf(maximum), sufficient_width: width,
    degree_norms: totals.map(String)};
}

// Independent Walsh transform of the exact coefficient functions on a small
// Boolean cube. Integer convolution supplies the function at every input.
// Characters enumerate each labelled multilinear sign monomial exactly once.
function checkWalsh(rows, frozen, horizon) {
  let unknowns = 0;
  for (let k = 1; k <= 9; k++) unknowns += Math.floor(horizon / k) - Math.floor(frozen / k);
  if (unknowns > 12) throw Error("brute-force check exceeds twelve variables");
  const size = 2 ** unknowns;
  const spectra = Array.from({length: horizon + 1}, () => Array(size).fill(0n));
  for (let mask = 0; mask < size; mask++) {
    let nextVariable = 0;
    let previous = Array(horizon + 1).fill(0n);
    previous[0] = 1n;
    for (let k = 1; k <= 9; k++) {
      const current = Array(horizon + 1).fill(0n);
      for (let j = 0; k * j <= horizon; j++) {
        let sign = 1n;
        if (k * j > frozen) sign = (mask >> nextVariable++) & 1 ? -1n : 1n;
        else if (j > 0 && rows[k - 1][j - 1] === "-") sign = -1n;
        for (let n = k * j; n <= horizon; n++) current[n] += sign * previous[n - k * j];
      }
      previous = current;
    }
    for (let n = 0; n <= horizon; n++) spectra[n][mask] = previous[n];
  }
  const norms = spectra.map(values => {
    for (let stride = 1; stride < size; stride *= 2) {
      for (let start = 0; start < size; start += 2 * stride) {
        for (let j = start; j < start + stride; j++) {
          const a = values[j], b = values[j + stride];
          values[j] = a + b;
          values[j + stride] = a - b;
        }
      }
    }
    if (values.some(v => v % BigInt(size) !== 0n)) throw Error("noninteger Fourier coefficient");
    return String(values.reduce((s, v) => s + (v < 0n ? -v : v), 0n) / BigInt(size));
  });
  if (JSON.stringify(norms) !== JSON.stringify(frozenNorms(rows, frozen, horizon).degree_norms)) {
    throw Error("Walsh transform and grouped row-subset norm disagree");
  }
  return {frozen, horizon, unknowns, assignments: size, degrees_checked: horizon + 1};
}

function auditWidths(rows) {
  const walsh = [[3,6], [4,7], [5,8]].map(([h,n]) => checkWalsh(rows,h,n));
  const cases = [117,119,112,106,98,90,80,72,66,64,58,50,40,30].map(h => [h,132]);
  cases.push([117,131], [64,137]);
  return {walsh, cases: cases.map(([h,n]) => frozenNorms(rows,h,n))};
}

module.exports = {frozenNorms, auditWidths};
if (require.main === module) {
  const fs = require("node:fs");
  const rows = JSON.parse(fs.readFileSync(process.argv[2] || "seed131-signs.json", "utf8")).rows;
  process.stdout.write(JSON.stringify(auditWidths(rows), null, 2) + "\n");
}
