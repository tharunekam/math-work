"use strict";

// node adjacent-digit-obstruction.js
// The unshifted cutoff is small enough that coefficient additions are exact
// with Number: at every degree each signed partition contributes +/-1 and
// the total unsigned partition count through degree 26 is at most 1549.
const N = 26;

function isPowerOfTwo(n) { return n > 0 && (n & (n - 1)) === 0; }

// Use the original row entries at 2^j and 3*2^j as independent signs.
// alpha_j = row(2^j), beta_j = row(3*2^j) alpha_j alpha_(j+1).
// Multiplying signs twice cancels them.
function olderCoordinates(m) {
  const indices = new Set();
  function toggle(i) { if (indices.has(i)) indices.delete(i); else indices.add(i); }
  for (let bit = 1; bit <= m; bit *= 2) {
    if (!(m & bit)) continue;
    toggle(bit);
    if (m & (2 * bit)) {
      toggle(3 * bit);
      toggle(bit);
      toggle(2 * bit);
    }
  }
  return [...indices];
}

function convolutionSearch() {
  const row = Array.from({length: 10}, (_, k) => Array(k ? Math.floor(N / k) + 1 : 1).fill(0));
  const partial = Array.from({length: 10}, () => Array(N + 1).fill(0));
  for (let k = 0; k <= 9; k++) { row[k][0] = 1; partial[k][0] = 1; }
  const stages = [null];
  for (let d = 1; d <= N; d++) {
    const fixed = [], free = [];
    for (let k = 1; k <= 9; k++) {
      if (d % k !== 0) continue;
      const m = d / k;
      if (isPowerOfTwo(m) || (m % 3 === 0 && isPowerOfTwo(m / 3))) free.push([k,m]);
      else fixed.push([k,m,olderCoordinates(m)]);
    }
    stages.push({fixed, free});
  }

  const counts = Array(N + 1).fill(0);
  counts[0] = 1;
  const failures = {};
  function visit(d) {
    const {fixed, free} = stages[d];
    for (const [k,m,factors] of fixed) {
      row[k][m] = factors.reduce((v,i) => v * row[k][i], 1);
    }
    for (const [k,m] of free) row[k][m] = 0;
    const base = Array(10).fill(0);
    for (let k = 1; k <= 9; k++) {
      base[k] = base[k - 1];
      for (let j = 1; k * j <= d; j++) base[k] += row[k][j] * partial[k - 1][d - k * j];
    }
    for (let mask = 0; mask < 2 ** free.length; mask++) {
      if (d === 1 && (mask & 1)) continue; // normalize by X -> -X
      const signs = free.map((_, i) => (mask >> i) & 1 ? -1 : 1);
      const c = signs.reduce((sum, v) => sum + v, base[9]);
      if (d === N) failures[c] = (failures[c] || 0) + 1;
      if (Math.abs(c) > 1) continue;
      counts[d]++;
      if (d === N) continue;
      // Every newly supplied sign has degree d, so its contribution to any
      // partial product is its sign times all the remaining constant terms.
      let delta = 0, i = 0;
      for (let k = 1; k <= 9; k++) {
        if (i < free.length && free[i][0] === k) {
          row[k][free[i][1]] = signs[i];
          delta += signs[i++];
        }
        partial[k][d] = base[k] + delta;
      }
      visit(d + 1);
    }
  }
  visit(1);
  return {normalized_survivors: counts, degree_26_coefficients: failures};
}

// Index original alpha and beta parameters in the first degree where they
// enter the product. Two 31-bit limbs contain all 43 variables.
function walshSearch() {
  const vars = [], active = Array.from({length: N + 1}, () => []);
  const index = new Map();
  for (let d = 1; d <= N; d++) for (let k = 1; k <= 9; k++) {
    for (let j = 0; k * 2 ** j <= d; j++) for (const edge of [0,1]) {
      if (k * (edge ? 3 : 1) * 2 ** j !== d) continue;
      const id = vars.length;
      vars.push([k,j,edge]);
      active[d].push(id);
      index.set([k,j,edge].join(), id);
    }
  }
  if (vars.length > 62) throw Error("increase mask width");
  const rowWords = [[]];
  for (let k = 1; k <= 9; k++) {
    const words = [];
    for (let m = 0; k * m <= N; m++) {
      let lo = 0, hi = 0;
      for (let j = 0; 2 ** j <= m; j++) {
        if (!(m & (1 << j))) continue;
        for (const edge of (m & (2 << j)) ? [0,1] : [0]) {
          const id = index.get([k,j,edge].join());
          if (id === undefined) throw Error("missing digit or pair");
          if (id < 31) lo |= 1 << id;
          else hi |= 1 << (id - 31);
        }
      }
      words.push([lo, hi]);
    }
    rowWords.push(words);
  }

  // Enumerate the original nine multiplicities, independently of the
  // coefficient recurrence. Each partition gives one Walsh character.
  const terms = Array.from({length: N + 1}, () => []);
  function partitions(k, degree, lo, hi) {
    if (k > 9) { terms[degree].push([lo,hi]); return; }
    for (let m = 0; degree + k * m <= N; m++) {
      const [a,b] = rowWords[k][m];
      partitions(k + 1, degree + k * m, lo ^ a, hi ^ b);
    }
  }
  partitions(1,0,0,0);
  const parity = new Uint8Array(65536);
  for (let i = 1; i < parity.length; i++) parity[i] = parity[i >> 1] ^ (i & 1);
  function character(a,b,x,y) {
    const t = (a & x) ^ (b & y);
    return parity[t & 65535] === parity[t >>> 16] ? 1 : -1;
  }

  const stages = [null];
  for (let d = 1; d <= N; d++) {
    const ids = active[d], old = [], fresh = [];
    const masks = [];
    for (let z = 0; z < 2 ** ids.length; z++) {
      let x = 0, y = 0;
      ids.forEach((id,i) => {
        if (!(z & (1 << i))) return;
        if (id < 31) x |= 1 << id; else y |= 1 << (id - 31);
      });
      masks.push([x,y]);
    }
    const [newLo,newHi] = masks[masks.length - 1];
    for (const p of terms[d]) {
      if ((p[0] & newLo) || (p[1] & newHi)) fresh.push(p); else old.push(p);
    }
    stages.push({old,fresh,masks});
  }
  const counts = Array(N + 1).fill(0);
  counts[0] = 1;
  const failures = {};
  let witness = null;
  function visit(d,x,y) {
    const {old,fresh,masks} = stages[d];
    let base = 0;
    for (const [a,b] of old) base += character(a,b,x,y);
    for (const [m,n] of masks) {
      const x1 = x | m, y1 = y | n;
      let c = base;
      for (const [a,b] of fresh) c += character(a,b,x1,y1);
      if (d === N) failures[c] = (failures[c] || 0) + 1;
      if (Math.abs(c) > 1) continue;
      counts[d]++;
      if (d === N - 1 && !witness) {
        witness = vars.map(([k,j,edge],id) => {
          const bit = id < 31 ? (x1 >> id) & 1 : (y1 >> (id - 31)) & 1;
          return [k,j,edge ? "pair" : "digit",bit ? -1 : 1];
        });
      }
      if (d < N) visit(d + 1,x1,y1);
    }
  }
  visit(1,0,0);
  return {labelled_survivors: counts, degree_26_coefficients: failures,
    variable_count: vars.length, partition_counts: terms.map(v => v.length), degree_25_witness: witness};
}

function certificate() {
  const rows = convolutionSearch();
  const walsh = walshSearch();
  if (rows.normalized_survivors.slice(1).some((v,i) => 2*v !== walsh.labelled_survivors[i+1])
      || JSON.stringify(rows.degree_26_coefficients) !== '{"7":104}'
      || JSON.stringify(walsh.degree_26_coefficients) !== '{"7":208}'
      || Math.max(...walsh.partition_counts) !== 1549) throw Error("incompatible certificates");
  return {horizon:N, convolution:rows, walsh};
}

module.exports = {certificate};
if (require.main === module) process.stdout.write(JSON.stringify(certificate(), null, 2) + "\n");
