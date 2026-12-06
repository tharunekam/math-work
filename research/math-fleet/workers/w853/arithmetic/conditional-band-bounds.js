"use strict";

// Exact lower bounds for the Toeplitz permanent band-ordering problem A085807.
// Run "node conditional-band-bounds.js" to reproduce all receipt rows.
function natural(n) {
  return Array.from({length: n}, (_, i) => i);
}

function validate(n, f) {
  if (!Number.isInteger(n) || n < 3 || n > 21 || f.length !== n || f[0] !== 0 ||
      f.some(x => !Number.isInteger(x) || x < 0 || x >= n) || new Set(f).size !== n) {
    throw Error("Invalid order or band permutation (current subset driver supports 3..21).");
  }
}

function subsetPermanent(n, entries, retain) {
  const size = 1 << n;
  const degree = new Uint8Array(size);
  const column = new Uint8Array(size);
  for (let i = 0; i < n; ++i) column[1 << i] = i;
  const values = Array(size);
  values[0] = 1n;
  for (let mask = 1; mask < size; ++mask) {
    degree[mask] = degree[mask & (mask - 1)] + 1;
    const row = entries[degree[mask] - 1];
    let sum = 0n;
    for (let rest = mask; rest; rest &= rest - 1) {
      const bit = rest & -rest;
      const weight = row[column[bit]];
      if (weight) sum += weight * values[mask ^ bit];
    }
    values[mask] = retain === undefined ? sum : sum & retain;
  }
  return values[size - 1];
}

function digitWidth(n, entryBound) {
  let upper = 1n;
  for (let i = 1; i <= n; ++i) upper *= BigInt(i * entryBound);
  return BigInt(upper.toString(2).length);
}

function matrix(n, bandEntry) {
  return Array.from({length: n}, (_, i) =>
    Array.from({length: n}, (_, j) => bandEntry(Math.abs(i - j))));
}

// Extract [X^r Y^s] per(D + X DeltaPlus + Y DeltaMinus) for r<=K,s<=J.
// An empty digit between rows absorbs the X-overflow before every truncation.
function signedCoefficients(n, f, K, J) {
  validate(n, f);
  if (![K, J].every(x => Number.isInteger(x) && x >= 0 && x <= n)) throw Error("Bad degrees.");
  const bits = digitWidth(n, 2 * (n - 1));
  const pitch = BigInt(K + 2) * bits;
  const digit = (1n << bits) - 1n;
  const rowMask = (1n << (BigInt(K + 1) * bits)) - 1n;
  let keep = 0n;
  for (let s = 0; s <= J; ++s) keep |= rowMask << (BigInt(s) * pitch);
  const entries = matrix(n, d => {
    const delta = f[d] - d;
    if (delta > 0) return BigInt(d) + (BigInt(delta) << bits);
    if (delta < 0) return BigInt(d) + (BigInt(-delta) << pitch);
    return BigInt(d);
  });
  const packed = subsetPermanent(n, entries, keep);
  return Array.from({length: K + 1}, (_, r) => Array.from({length: J + 1}, (_, s) =>
    (packed >> (BigInt(r) * bits + BigInt(s) * pitch)) & digit));
}

function signedMargin(C, K, J) {
  if (J % 2 !== 1 || J < 1 || K < 0 || K >= C.length || J >= C[0].length) throw Error("Bad truncation.");
  let margin = -C[0][0];
  for (let r = 0; r <= K; ++r)
    for (let s = 0; s <= J; ++s) margin += s % 2 ? -C[r][s] : C[r][s];
  return margin;
}

// Return exact lower margins times d^n e^n. The conditioning in mode
// zero is total occupation and in mode one adds the two presence indicators.
function lightSwap(n, d, e) {
  validate(n, natural(n));
  if (![d,e].every(Number.isInteger) || !(1 <= d && d < e && e < n)) throw Error("Bad transposition.");
  const D = BigInt(d), E = BigInt(e), bits = digitWidth(n, n - 1);
  const digit = (1n << bits) - 1n, pitch = BigInt(n + 1) * bits;
  const entries = matrix(n, j => j === d ? 1n << bits : j === e ? 1n << pitch : BigInt(j));
  const packed = subsetPermanent(n, entries);
  const scale = (D * E) ** BigInt(n);
  const q = k => D ** BigInt(n-k) * E ** BigInt(n+k);
  const groups = [new Map(), new Map()];
  let identity = 0n;
  for (let i = 0; i <= n; ++i) for (let j = 0; i+j <= n; ++j) {
    const coeff = (packed >> (BigInt(i) * bits + BigInt(j) * pitch)) & digit;
    if (!coeff) continue;
    const weight = coeff * D ** BigInt(i) * E ** BigInt(j);
    identity += weight;
    const t = i + j;
    for (let mode = 0; mode <= 1; ++mode) {
      const key = mode ? 4*t + 2*(i>0) + (j>0) : t;
      const g = groups[mode].get(key) || {mass: 0n, moment: 0n, t};
      g.mass += weight;
      g.moment += BigInt(i) * weight;
      groups[mode].set(key, g);
    }
  }
  return groups.map(parts => {
    let lower = 0n;
    for (const {mass, moment, t} of parts.values()) {
      const floor = moment / mass, rem = moment % mass;
      const k = 2*Number(floor) - t;
      lower += (mass - rem) * q(k);
      if (rem) lower += rem * q(k+2);
    }
    return lower - scale*identity;
  });
}

function* arrangements(a) {
  if (!a.length) { yield []; return; }
  for (let i = 0; i < a.length; ++i) {
    for (const rest of arrangements(a.filter((_, j) => j !== i))) yield [a[i], ...rest];
  }
}

function suite(n) {
  const row = {n, transposeTrials: 0, totalOnlyPassed: 0, totalAndPresencePassed: 0,
    signed23Passed: 0, signed33Passed: 0, lowBlock: n <= 14 ? 5 : 4,
    lowBlockTrials: 0, lowBlockSigned35Passed: 0, smallestLowBlockSigned35Margin: null};
  for (let d = 1; 2*d+1 < n; ++d) for (let e = d+1; e+d < n; ++e) {
    ++row.transposeTrials;
    const [total, presence] = lightSwap(n,d,e);
    row.totalOnlyPassed += Number(total > 0n);
    row.totalAndPresencePassed += Number(presence > 0n);
    const f = natural(n); f[d] = e; f[e] = d;
    const C = signedCoefficients(n,f,3,3);
    row.signed23Passed += Number(signedMargin(C,2,3) > 0n);
    row.signed33Passed += Number(signedMargin(C,3,3) > 0n);
  }
  for (const assignment of arrangements(natural(row.lowBlock+1).slice(1))) {
    const f = [0,...assignment,...natural(n).slice(row.lowBlock+1)];
    if (f.every((j,i) => i === j)) continue;
    ++row.lowBlockTrials;
    const margin = signedMargin(signedCoefficients(n,f,3,5),3,5);
    row.lowBlockSigned35Passed += Number(margin > 0n);
    if (row.smallestLowBlockSigned35Margin === null || margin < BigInt(row.smallestLowBlockSigned35Margin))
      row.smallestLowBlockSigned35Margin = String(margin);
  }
  return row;
}
module.exports = {lightSwap,signedCoefficients,signedMargin,suite};
if (require.main === module) {
  const orders = process.argv.length > 2 ? process.argv.slice(2).map(Number) : [11,12,13,14,15,16,17];
  console.log(JSON.stringify(orders.map(suite),null,2));
}
