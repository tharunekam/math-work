import assert from "node:assert/strict";
import {finiteModel} from "./alteration.mjs";

function choose(n,k) {
  if (k < 0 || k > n) return 0n;
  k = Math.min(k, n-k);
  let value = 1n;
  for (let j = 1; j <= k; j++) value = value * BigInt(n+1-j) / BigInt(j);
  return value;
}

// In one role every anchor occurs in exactly f of the M=fq support positions.
function occupiedChoices(q,f,r) {
  let coefficients = [1n];
  const choices = [0n];
  const binomial = Array.from({length:f+1}, (_,i) => choose(f,i));
  for (let k = 1; k <= Math.min(r,q); k++) {
    const next = Array(r+1).fill(0n);
    for (let i = 0; i < coefficients.length; i++) {
      for (let j = 1; j <= f && i+j <= r; j++) next[i+j] += coefficients[i] * binomial[j];
    }
    coefficients = next;
    choices[k] = choose(q,k) * coefficients[r];
  }
  return choices;
}

function denseNumerator(q,f,r,S) {
  const choices = occupiedChoices(q,f,r);
  let current = [1n];
  for (let role = 0; role < 4; role++) {
    const next = Array(S+1).fill(0n);
    for (let i = 0; i < current.length; i++) {
      for (let k = 1; k < choices.length && i+k <= S; k++) {
        next[i+k] += current[i] * choices[k];
      }
    }
    current = next;
  }
  return current.reduce((a,b) => a+b, 0n);
}

export function balancedAt(q,f,r,S) {
  const M = q*f;
  if (M < r) return 0;
  const samples = choose(M,r);
  // Four independent coordinate permutations, and C(M,r) possible dense tuples.
  const dense = denseNumerator(q,f,r,S);
  const denseDen = samples ** 3n;
  const same = BigInt(f-1);
  const alternatives = BigInt(M-1);
  const cross = 2n*same*alternatives - same*same;
  const pair = choose(M,2) * cross**2n;
  const pairDen = alternatives**4n;
  const damage = (dense*pairDen + pair*denseDen) / (pairDen*denseDen);
  if (damage >= BigInt(M)) return 0;
  return M-Number(damage);
}

export function balancedModel(r,S,q0 = 100) {
  const base = finiteModel(r,S,true,q0);
  const capacity = base.capacity.slice();
  for (let q = 0; 4*q < capacity.length; q++) {
    let best = 0;
    for (let f = 3; f <= 12; f++) best = Math.max(best, balancedAt(q,f,r,S));
    for (let n = 4*q; n < capacity.length && n < 4*q+4; n++) {
      capacity[n] = Math.max(capacity[n], best);
    }
  }
  const attained = new Uint8Array(base.cutoff+1);
  for (const [n,cells] of capacity.entries()) {
    for (let e = 0; e <= cells; e++) {
      const k = n*(n-1)/2-2*e;
      if (k >= 0 && k <= base.cutoff) attained[k] = 1;
    }
  }
  const missing = Array.from(attained, (_,k) => k).filter(k => !attained[k]);
  return {capacity,cutoff:base.cutoff,infinite:base.infinite,missing};
}

// Directly enumerate four independent balanced assignments on six positions.
export function auditSmallBalanced() {
  const role = [];
  for (let mask = 0; mask < 64; mask++) {
    if (Array.from({length:6}, (_,j) => (mask >> j) & 1).reduce((a,b) => a+b,0) === 3) role.push(mask);
  }
  const sampled = [0,1,2];
  const histogram = Array(9).fill(0);
  let conflicts = 0;
  for (const a of role) for (const b of role) for (const c of role) for (const d of role) {
    const coordinates = [a,b,c,d];
    const size = coordinates.reduce((sum,mask) =>
      sum + new Set(sampled.map(j => (mask >> j) & 1)).size,0);
    histogram[size]++;
    const equal = coordinates.map(mask => (mask & 1) === ((mask >> 1) & 1));
    if ((equal[0] || equal[1]) && (equal[2] || equal[3])) conflicts++;
  }
  for (let S = 0; S <= 8; S++) {
    const count = histogram.slice(0,S+1).reduce((a,b) => a+b,0);
    assert.equal(BigInt(count)*choose(6,3)**4n, denseNumerator(2,3,3,S)*BigInt(20**4));
  }
  assert.equal(conflicts*625, 256*20**4);
  return {assignments:20**4,histogram,conflicts};
}
