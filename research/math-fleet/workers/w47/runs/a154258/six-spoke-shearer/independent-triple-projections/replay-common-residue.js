"use strict";

const fs = require("node:fs");

function primeDivisors(value) {
  const factors = [];
  for (let q = 2; q*q <= value; q++) {
    if (value % q) continue;
    factors.push(q);
    while (value % q === 0) value /= q;
  }
  if (value > 1) factors.push(value);
  return factors;
}

function dimensions(row) {
  const {support, mode, prime, D, exact_period:period} = row;
  if (D !== support.reduce((a,b) => a*b, 1) || ![1,3].includes(mode) || period !== 2*mode*D) {
    throw Error("Inconsistent support or period");
  }
  if (primeDivisors(prime)[0] !== prime || 2*(prime-1)**2 > Number.MAX_SAFE_INTEGER) {
    throw Error("Modulus must be prime and its modular products must be exact");
  }
  return {support, mode, prime, D, period};
}

function complement(support, mask) {
  return support.reduce((a,q,i) => (mask & (1<<i)) ? a : a*q, 1);
}

function fibonacciTable(D, prime) {
  const f = new Uint32Array(6*D+2);
  f[1] = 1;
  for (let n = 2; n < f.length; n++) f[n] = (f[n-1]+f[n-2]) % prime;
  return f;
}

function fastFib(n, prime) {
  if (n === 0) return [0,1];
  const [a,b] = fastFib(Math.floor(n/2), prime);
  const c = a*((2*b+prime-a)%prime)%prime;
  const d = (a*a+b*b)%prime;
  return n%2 ? [d,(c+d)%prime] : [c,d];
}

function groupedWeights(xs, squares, D, prime, comp) {
  const values = new Uint16Array(prime);
  const counts = new Uint16Array(prime);
  const stamp = new Int32Array(prime).fill(-1);
  for (let g = 0; g < comp; g++) {
    for (let t = g; t < D; t += comp) for (const x of xs) {
      const r = (x+squares[t])%prime;
      if (stamp[r] !== g) { stamp[r] = g; counts[r] = 0; }
      if (counts[r] === 65535) throw Error("Count overflow");
      values[r] = Math.max(values[r], ++counts[r]);
    }
  }
  return values;
}

function transposeHistogram(xs, squares, prime) {
  const prefix = new Uint32Array(prime+1);
  for (const x of xs) for (const y of squares) prefix[(x+y)%prime+1]++;
  for (let r = 0; r < prime; r++) prefix[r+1] += prefix[r];
  const next = prefix.slice(0,prime);
  const ids = new Uint16Array(prefix[prime]);
  if (squares.length > 65536) throw Error("Index overflow");
  for (const x of xs) for (let t = 0; t < squares.length; t++) {
    ids[next[(x+squares[t])%prime]++] = t;
  }
  return {prefix, ids};
}

function transposedWeights(histogram, comp, prime) {
  const {prefix,ids} = histogram;
  const stamp = new Int32Array(comp).fill(-1);
  const counts = new Uint32Array(comp);
  const values = new Uint16Array(prime);
  for (let r = 0; r < prime; r++) {
    let best = 0;
    for (let i = prefix[r]; i < prefix[r+1]; i++) {
      const g = ids[i]%comp;
      if (stamp[g] !== r) { stamp[g] = r; counts[g] = 0; }
      best = Math.max(best, ++counts[g]);
    }
    if (best > 65535) throw Error("Count overflow");
    values[r] = best;
  }
  return values;
}

const phaseSets = [[0,3], [1,4], [2,5], [0,1,2,3,4,5]];

function summarize(weights, mask, prime) {
  const maxima = weights.map(w => w.reduce((a,b) => Math.max(a,b),0));
  const sums = [], frontiers = [];
  for (const phases of phaseSets) {
    let best = -1, residue = -1;
    const maxRight = [], witnesses = [];
    for (let r = 0; r < prime; r++) {
      const score = phases.reduce((s,j) => s+weights[j][r],0);
      if (score > best) { best = score; residue = r; }
      if (phases.length === 2) {
        const a = weights[phases[0]][r], b = weights[phases[1]][r];
        if (maxRight[a] === undefined || maxRight[a] < b) {
          maxRight[a] = b;
          witnesses[a] = r;
        }
      }
    }
    sums.push({phases, old:phases.reduce((s,j) => s+maxima[j],0), exact:best, residue});
    if (phases.length === 2) {
      const points = [];
      let right = -1;
      for (let a = maxRight.length-1; a >= 0; a--) {
        if (maxRight[a] === undefined || maxRight[a] <= right) continue;
        right = maxRight[a];
        points.push([a,right,witnesses[a]]);
      }
      frontiers.push({phases,points});
    }
  }
  return {mask,individual_maxima:maxima,common_residue:sums,pair_frontiers:frontiers};
}

function replay(row) {
  const {support,mode,prime,D,period} = dimensions(row);
  const f = fibonacciTable(D,prime);
  const isPeriod = n => f[n] === 0 && f[n+1] === 1;
  if (!isPeriod(period) || primeDivisors(period).some(q => isPeriod(period/q))) throw Error("Incorrect period");
  const half = period/2, delta = f[half]**2%prime;
  const bases = mode === 1 ? [0] : [0,1];
  const ordinary = [2,4].flatMap(j => Array.from({length:D},(_,s) => f[6*s+j]));
  const independent = [2,4].flatMap(j => Array.from({length:D},(_,s) => fastFib(6*s+j,prime)[0]));
  const squares = Array.from({length:6},(_,j) => Array.from({length:D},(_,t) => f[6*t+j]**2%prime));
  const transposed = bases.map(j => {
    const ys = Array.from({length:D},(_,t) => fastFib(6*t+j,prime)[0]**2%prime);
    return transposeHistogram(independent,ys,prime);
  });
  const masks = [];
  for (let mask = 1; mask < 8; mask++) {
    const comp = complement(support,mask);
    const direct = squares.map(ys => groupedWeights(ordinary,ys,D,prime,comp));
    const reduced = transposed.map(table => transposedWeights(table,comp,prime));
    for (let j = 0; j < 6; j++) {
      const rep = mode === 1 || j%3 === 0 ? 0 : 1;
      const shift = j%2 === rep%2 ? 0 : rep === 0 ? delta : -delta;
      for (let r = 0; r < prime; r++) {
        if (direct[j][r] !== reduced[rep][(r-shift+prime)%prime]) throw Error("Residue-level disagreement");
      }
    }
    masks.push(summarize(direct,mask,prime));
  }
  return {prime,exact_period:period,support,mode,D,half_period:half,delta_even:delta,masks};
}

for (const path of process.argv.slice(2)) {
  for (const row of JSON.parse(fs.readFileSync(path,"utf8"))) {
    if (JSON.stringify(replay(row)) !== JSON.stringify(row)) throw Error("Receipt mismatch for "+row.prime);
    process.stdout.write("Verified common-residue frontiers for "+row.prime+"\n");
  }
}
