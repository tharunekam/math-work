import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";

const triangle = n => n * (n - 1) / 2;
const digest = x => createHash("sha256").update(JSON.stringify(x)).digest("hex");

function stirlingRow(r) {
  const row = Array(r + 1).fill(0n);
  row[0] = 1n;
  for (let n = 1; n <= r; n++) {
    for (let k = n; k > 0; k--) row[k] = BigInt(k) * row[k] + row[k-1];
    row[0] = 0n;
  }
  return row;
}

// Count four independent coordinate functions with total image size at most S.
function fourCoordinateCounts(one, S) {
  let coefficients = [1n];
  for (let role = 0; role < 4; role++) {
    const next = Array(S + 1).fill(0n);
    for (let occupied = 0; occupied < coefficients.length; occupied++) {
      for (let k = 1; k < one.length && occupied + k <= S; k++) {
        next[occupied+k] += coefficients[occupied] * one[k];
      }
    }
    coefficients = next;
  }
  return coefficients;
}

function occupiedNumerator(q, r, S) {
  const row = stirlingRow(r);
  const choices = [0n];
  let falling = 1n;
  for (let k = 1; k <= Math.min(q, r); k++) {
    falling *= BigInt(q+1-k);
    choices.push(falling * row[k]);
  }
  return fourCoordinateCounts(choices, S).reduce((sum, x) => sum + x, 0n);
}

export function alteration(q, r, S, crossOnly = false) {
  if (q === 0) return {capacity: 0, initial: 0};
  const Q = BigInt(q);
  const denominator = Q ** BigInt(4*r);
  const collision = crossOnly ? (2n*Q-1n) ** 2n : 6n*Q*Q - 8n*Q + 3n;
  const pairNumerator = collision * (denominator / Q ** 4n);
  const denseNumerator = occupiedNumerator(q, r, S);
  let best = 0;
  let initial = 0;
  let choose = 0n;
  for (let count = 1; ; count++) {
    const M = BigInt(count);
    if (count === r) choose = 1n;
    if (count > r) choose = choose * M / BigInt(count-r);
    const expectedDamage = M*(M-1n)/2n * pairNumerator + choose * denseNumerator;
    // Survivors are integral and some sample attains at least its expectation.
    const lower = count - Number(expectedDamage / denominator);
    if (lower > best) {
      best = lower;
      initial = count;
    }
    // The unrounded lower bound is concave in count. Once its ceiling
    // falls below an earlier maximum, later counts cannot improve it.
    if (lower < best) break;
  }
  return {capacity: best, initial};
}

// Bound the expected number of dense r-tuples among 8q draws for all q>=q0.
// The bound on each coefficient scales as q^(occupied-3r).
export function uniformAt(q0, r, S, crossOnly = false) {
  assert.ok(S < 3*r);
  const q = BigInt(q0);
  const row = stirlingRow(r);
  const coefficients = fourCoordinateCounts(row, S);
  let numerator = 0n;
  for (let d = 0; d <= S; d++) numerator += coefficients[d] * q ** BigInt(d);
  numerator *= (8n*q) ** BigInt(r);
  let factorial = 1n;
  for (let i = 2; i <= r; i++) factorial *= BigInt(i);
  const denominator = factorial * q ** BigInt(4*r);
  const pairLoss = crossOnly ? 128 : 192;
  const maximumLoss = pairLoss + Number(numerator / denominator);
  assert.ok(8*q0 - maximumLoss >= 6*q0 + 5);
  const denseMillionths = (1000000n*numerator + denominator - 1n) / denominator;
  return {q0, drawsPerClass: 8, pairLoss, denseUpperMillionths: denseMillionths.toString(),
    guaranteed: 8*q0-maximumLoss, required: 6*q0+5};
}

export function finiteModel(r, S, crossOnly = false, q0 = 100) {
  const base = 4*q0;
  const cutoff = triangle(base-2);
  const qs = Array.from({length: q0+2}, (_,q) => alteration(q, r, S, crossOnly));
  const capacity = Array.from({length: base+4}, (_, order) => {
    const q = Math.floor(order/4);
    const odd = q%2 === 1 ? q : Math.max(0, q-1);
    const fixedDesign = Math.min(r-1, odd*odd);
    const twoRegular = q >= 4 && Math.floor(S/2) < r ? 2*q : 0;
    return Math.max(qs[q].capacity, fixedDesign, twoRegular);
  });
  const infinite = uniformAt(q0, r, S, crossOnly);
  assert.ok(2*capacity[base-1] >= 3*(base-1)-6);
  const attained = new Uint8Array(cutoff + 1);
  for (const [order, cells] of capacity.entries()) {
    for (let e = 0; e <= cells; e++) {
      const k = triangle(order)-2*e;
      if (k >= 0 && k <= cutoff) attained[k] = 1;
    }
  }
  const missing = Array.from(attained, (_,k) => k).filter(k => !attained[k]);
  return {cutoff, infinite, qs, capacity, missing};
}

export function requiredTotals(model, target, shift) {
  return model.missing.filter(k => k > target-shift).map(k => k+shift)
    .filter(total => total%3 === target%3);
}

export function verifyAlterationModels() {
  const profiles = [[811,4,27,42],[892,4,29,44],[893,5,29,44]];
  return profiles.map(([m,h,r,S]) => {
    const full = finiteModel(r,S);
    const sparse = finiteModel(r,S,true);
    const required = requiredTotals(full,m,h);
    const reduced = requiredTotals(sparse,m,h);
    const requiredSet = new Set(required);
    assert.ok(reduced.every(total => requiredSet.has(total)));
    return {m,h,r,S,cutoff:full.cutoff,uniform:full.infinite,crossUniform:sparse.infinite,
      completeList:required.length,last:required.at(-1),requiredSha256:digest(required),
      crossOnlyList:reduced.length,crossLast:reduced.at(-1),crossSha256:digest(reduced)};
  });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyAlterationModels(), null, 2));
}
