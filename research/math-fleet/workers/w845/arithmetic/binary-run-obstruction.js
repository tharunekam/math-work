"use strict";

// node binary-run-obstruction.js
// Horizon 35 has only 6,615 nine-part partitions in its largest coefficient.
// Every ordinary signed integer accumulation below is exact in JavaScript.
const N = 35;

// Every maximal run gives an integer supported on that contiguous set of bits.
function bitRuns(m) {
  const runs = [];
  let group = 0;
  for (let bit = 1; bit <= 2*m; bit *= 2) {
    if (m & bit) group += bit;
    else if (group) { runs.push(group); group = 0; }
  }
  return runs;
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
      const runs = bitRuns(m);
      if (runs.length === 1) free.push([k,m]);
      else fixed.push([k,m,runs]);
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
  return {normalized_survivors: counts, final_coefficient_histogram: failures};
}



// Independently enumerate the free parameters by their binary numeral
// 11...100...0, then extract the runs used by each multiplicity with a
// binary-string scan rather than the preceding bit arithmetic.
function walshSearch() {
  const vars = [], active = Array.from({length:N+1}, () => []), ids = new Map();
  for (let degree = 1; degree <= N; degree++) for (let k = 1; k <= 9; k++) {
    const m = degree / k;
    if (!Number.isInteger(m) || !/^1+0*$/.test(m.toString(2))) continue;
    const i = vars.length;
    vars.push([k,m]);
    active[degree].push(i);
    ids.set(k + "," + m, i);
  }
  if (vars.length > 62) throw Error("increase bitmask width");
  const rowWords = [[]];
  for (let k = 1; k <= 9; k++) {
    const words = [];
    for (let m = 0; k*m <= N; m++) {
      let lo = 0, hi = 0;
      const numeral = m.toString(2);
      for (const part of numeral.matchAll(/1+/g)) {
        const length = part[0].length, shift = numeral.length - part.index - length;
        const byItself = (2 ** length - 1) * 2 ** shift;
        const i = ids.get(k + "," + byItself);
        if (i === undefined) throw Error("missing run coordinate");
        if (i < 31) lo |= 1 << i; else hi |= 1 << (i-31);
      }
      words.push([lo,hi]);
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
    stages.push({oldLo: Uint32Array.from(old,p => p[0]), oldHi: Uint32Array.from(old,p => p[1]), fresh,masks});
  }
  const counts = Array(N + 1).fill(0);
  counts[0] = 1;
  const failures = {};
  let witness = null;
  function visit(d,x,y) {
    const {oldLo,oldHi,fresh,masks} = stages[d];
    let negative = 0;
    for (let i = 0; i < oldLo.length; i++) {
      const v = (oldLo[i] & x) ^ (oldHi[i] & y);
      negative += parity[v & 65535] ^ parity[v >>> 16];
    }
    const base = oldLo.length - 2 * negative;
    for (const [m,n] of masks) {
      const x1 = x | m, y1 = y | n;
      let c = base;
      for (const [a,b] of fresh) c += character(a,b,x1,y1);
      if (d === N) failures[c] = (failures[c] || 0) + 1;
      if (Math.abs(c) > 1) continue;
      counts[d]++;
      if (d === N - 1 && !witness) {
        witness = vars.map(([k,m],id) => {
          const bit = id < 31 ? (x1 >> id) & 1 : (y1 >> (id - 31)) & 1;
          return [k,m,bit ? -1 : 1];
        });
      }
      if (d < N) visit(d + 1,x1,y1);
    }
  }
  visit(1,0,0);
  return {labelled_survivors: counts, final_coefficient_histogram: failures,
    variable_count: vars.length, partition_counts: terms.map(v => v.length), degree_34_witness: witness};
}


function certificate() {
  const convolution = convolutionSearch(), walsh = walshSearch();
  if (convolution.normalized_survivors.slice(1).some((v,i) => 2*v !== walsh.labelled_survivors[i+1])
      || Object.keys(convolution.final_coefficient_histogram).length !== 2
      || convolution.final_coefficient_histogram[-3] !== 8 || convolution.final_coefficient_histogram[-5] !== 8
      || Object.keys(walsh.final_coefficient_histogram).length !== 4
      || [-5,-3,3,5].some(v => walsh.final_coefficient_histogram[v] !== 8)
      || walsh.labelled_survivors[N-1] !== 16 || walsh.labelled_survivors[N] !== 0
      || Math.max(...walsh.partition_counts) !== 6615) throw Error("independent certificates disagree");
  return {horizon:N, convolution, walsh};
}

module.exports = {certificate};
if (require.main === module) process.stdout.write(JSON.stringify(certificate(), null, 2) + "\n");
