"use strict";

// Enumerate all m with m^2=m modulo lcm(1,...,n) by CRT.
// Test whether (m,m+width] admits distinct multiples by augmenting paths.
const assert = require("node:assert/strict");

function primePowers(n) {
  const powers = [];
  for (let p = 2; p <= n; p++) {
    let prime = true;
    for (let d = 2; d*d <= p; d++) if (p%d === 0) { prime = false; break; }
    if (!prime) continue;
    let q = p;
    while (q*p <= n) q *= p;
    powers.push(q);
  }
  return powers;
}

function matching(firstResidues, width) {
  const owner = new Int16Array(width+1);
  const seen = new Int16Array(width+1);
  function add(d, mark) {
    const first = d-firstResidues[d];
    for (let y = first; y <= width; y += d) {
      if (seen[y] === mark) continue;
      seen[y] = mark;
      if (owner[y] === 0 || add(owner[y], mark)) {
        owner[y] = d;
        return true;
      }
    }
    return false;
  }
  for (let d = firstResidues.length-1; d >= 1; d--) if (!add(d,d)) return false;
  return true;
}

function check(n) {
  const powers = primePowers(n);
  const period = powers.reduce((p,q) => p*BigInt(q),1n);
  const masks = powers.map(q => {
    const component = period/BigInt(q);
    let inv = 1n;
    while ((component*inv)%BigInt(q) !== 1n) inv++;
    return component*inv;
  });
  let width = 0;
  let worst = 0n;
  let count = 0;
  let brute = n <= 9 ? new Set() : null;
  function visit(i, m) {
    if (i < masks.length) {
      visit(i+1,m);
      visit(i+1,(m+masks[i])%period);
      return;
    }
    count++;
    assert.equal((m*m-m)%period,0n);
    if (brute) brute.add(m.toString());
    const residues = Array.from({length:n+1},(_,d) => d ? Number(m%BigInt(d)) : 0);
    if (width >= n && matching(residues,width)) return;
    let lo = Math.max(n-1,width);
    let hi = Math.max(n,lo+1);
    while (!matching(residues,hi)) hi *= 2;
    while (hi-lo > 1) {
      const middle = Math.floor((lo+hi)/2);
      if (matching(residues,middle)) hi = middle;
      else lo = middle;
    }
    width = hi;
    worst = m;
  }
  visit(0,0n);
  assert.equal(count,2**powers.length);
  if (brute) {
    const direct = new Set();
    for (let m = 0n; m < period; m++) if ((m*m-m)%period === 0n) direct.add(m.toString());
    assert.deepEqual(brute,direct);
  }
  const resid = Array.from({length:n+1},(_,d) => d ? Number(worst%BigInt(d)) : 0);
  assert(matching(resid,width));
  assert(!matching(resid,width-1));
  return {n, idempotent_classes:count, maximum_slots:width, example_m:String(worst), period:String(period)};
}

const cutoffs = [...Array.from({length:35},(_,i) => i+2),42,48];
console.log(JSON.stringify(cutoffs.map(check),null,2));
