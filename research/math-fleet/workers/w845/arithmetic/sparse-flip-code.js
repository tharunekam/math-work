"use strict";

// node sparse-flip-code.js
// Exact dimensions over F_2 for the necessary sign-flip code of flat outputs.
// State bit j-1 stores h_(m-j), immediately before choosing h_m.
const period = 5040;

function partitionParity(length) {
  const a = new Uint8Array(length);
  a[0] = 1;
  for (let k = 1; k <= 9; ++k)
    for (let n = k; n < length; ++n) a[n] ^= a[n - k];
  return a;
}

function parity(x) {
  x ^= x >> 4;
  x ^= x >> 2;
  x ^= x >> 1;
  return x & 1;
}

function addTo(counter, key, amount) {
  counter.set(key, (counter.get(key) || 0n) + amount);
}

function dimension(count) {
  if (count <= 0n || (count & (count - 1n)) !== 0n)
    throw Error("expected power of two");
  return count.toString(2).length - 1;
}

const p = partitionParity(2 * period);
function allowed(m, state, bit) {
  // u=H(1+z+z^5+z^6+z^8), v=H(1+z^2+z^3+z^7+z^8).
  const u = bit ^ parity(state & 177);
  const v = bit ^ parity(state & 198);
  return (p[2 * m] || !u) && (p[2 * m + 1] || !v);
}

function extend(m, counts, allowedNextStates) {
  const next = new Map();
  for (const [state, count] of counts) {
    for (const bit of [0, 1]) {
      const nextState = ((state << 1) | bit) & 255;
      if (!allowed(m, state, bit)) continue;
      if (allowedNextStates && !allowedNextStates[nextState]) continue;
      addTo(next, nextState, count);
    }
  }
  return next;
}

function total(counts) {
  return Array.from(counts.values()).reduce((sum, count) => sum + count, 0n);
}

let counts = new Map([[0, 1n]]);
const ordinary = [];
const resets = [];
for (let m = 0; m < period; ++m) {
  counts = extend(m, counts);
  ordinary.push(dimension(total(counts)));
  if (counts.size === 1 && counts.has(0)) resets.push(m);
}
if (counts.size !== 1 || counts.get(0) !== (1n << 161n))
  throw Error("block boundary regression");

const canComplete = Array(period + 1);
canComplete[period] = new Uint8Array(256);
canComplete[period][0] = 1;
for (let m = period - 1; m >= 0; --m) {
  const possible = new Uint8Array(256);
  for (let state = 0; state < 256; ++state) {
    for (const bit of [0, 1]) {
      const end = ((state << 1) | bit) & 255;
      if (allowed(m, state, bit) && canComplete[m + 1][end]) possible[state] = 1;
    }
  }
  canComplete[m] = possible;
}

const extendible = [], pivots = [];
counts = new Map([[0, 1n]]);
for (let m = 0; m < period; ++m) {
  counts = extend(m, counts, canComplete[m + 1]);
  const dim = dimension(total(counts));
  if (dim > (extendible[m - 1] || 0)) pivots.push(m);
  extendible.push(dim);
}

// Independent elimination on the restricted lower-triangular convolution matrix.
function eliminate(length) {
  const even = [], odd = [], ratio = [];
  let mask = 0n, variables = 0;
  for (let j = 0; j < length; ++j) {
    even.push(p[2 * j]);
    odd.push(p[2 * j + 1]);
    if (even[j]) {
      ++variables;
      mask |= 1n << BigInt(j);
    }
    let coefficient = odd[j];
    for (let i = 1; i <= j; ++i) coefficient ^= even[i] & ratio[j - i];
    ratio.push(coefficient);
  }
  const pivots = new Map();
  let row = 0n;
  for (let j = 0; j < length; ++j) {
    row = (row << 1n) | BigInt(ratio[j]);
    if (odd[j]) continue;
    let value = row & mask;
    while (value) {
      const first = value & -value;
      if (pivots.has(first)) value ^= pivots.get(first);
      else {
        pivots.set(first, value);
        break;
      }
    }
  }
  const rank = pivots.size;
  if (variables - rank !== ordinary[length - 1])
    throw Error("independent rank does not match state count");
  return {length, variables, rank, dimension: variables - rank,
    extendibleDimension: extendible[length - 1]};
}

const checks = [20, 58, 66, 128, 5040].map(eliminate);
if (ordinary[65] !== 7 || extendible[65] !== 4 ||
    JSON.stringify(pivots.slice(0, 5)) !== "[0,34,40,60,132]")
  throw Error("short-prefix regression");
console.log(JSON.stringify({checks, resets, firstPivots: pivots.slice(0, 12)}));
