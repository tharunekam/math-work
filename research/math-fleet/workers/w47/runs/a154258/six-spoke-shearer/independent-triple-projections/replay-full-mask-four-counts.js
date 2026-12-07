"use strict";

const fs = require("node:fs");
const path = require("node:path");
const load = filename => JSON.parse(fs.readFileSync(path.join(__dirname,filename),"utf8"));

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


function fullFour(row, api) {
  const {D, prime:p, mode, support, exact_period:period} = row;
  const {fibonacciTable, fastFib, dimensions, primeDivisors} = api;
  dimensions(row);
  const f = fibonacciTable(D,p);
  const isPeriod = n => f[n] === 0 && f[n+1] === 1;
  if (!isPeriod(period) || primeDivisors(period).some(q => isPeriod(period/q))) throw Error("period");
  const half = period/2, delta = f[half]**2%p;
  function counts(j, side, fib) {
    const ys = Array.from({length:D},(_,t) => fib(6*t+j)**2%p);
    const out = new Uint16Array(p);
    for (let s=0; s<D; s++) {
      const a = fib(6*s+side);
      for (const b of ys) {
        const r=(a+b)%p;
        if (out[r]===65535) throw Error("count overflow");
        out[r]++;
      }
    }
    return out;
  }
  const direct = Array.from({length:6},(_,j) => [2,4].map(side => counts(j,side,n => f[n])));
  const reduced = (mode===1 ? [0] : [0,1]).map(j => [2,4].map(side => counts(j,side,n => fastFib(n,p)[0])));
  for (let j=0; j<6; j++) {
    const rep=mode===1 || j%3===0 ? 0 : 1;
    const shift=j%2===rep%2 ? 0 : rep===0 ? delta : -delta;
    for (let side=0; side<2; side++) for (let r=0; r<p; r++) {
      if (direct[j][side][r] !== reduced[rep][side][(r-shift+p)%p]) throw Error("phase translation");
    }
  }
  const results = [];
  for (const [j,k] of [[0,3],[1,4],[2,5]]) {
    const arrays = [...direct[j],...direct[k]];
    const base = 1+Math.max(...arrays.map(xs => xs.reduce((a,b) => Math.max(a,b),0)));
    if (base**4>Number.MAX_SAFE_INTEGER) throw Error("tuple encoding exceeds exact integer range");
    const encode = r => arrays.reduce((key,col) => key*base+col[r],0);
    const witness = new Map();
    for (let r=0; r<p; r++) {
      const key = encode(r);
      if (!witness.has(key)) witness.set(key,r);
    }
    const frontier = [];
    for (const key of Array.from(witness.keys()).sort((a,b)=>b-a)) {
      const r=witness.get(key), q=arrays.map(v=>v[r]);
      if (!frontier.some(x=>x[1]>=q[1] && x[2]>=q[2] && x[3]>=q[3])) frontier.push([...q,r]);
    }
    // Verify maximality independently of the sort order by checking both directions.
    function dominates(q, r) {
      return q[0]>=arrays[0][r] && q[1]>=arrays[1][r] && q[2]>=arrays[2][r] && q[3]>=arrays[3][r];
    }
    for (const q of frontier) {
      if (q.slice(0,4).some((x,i)=>x!==arrays[i][q[4]])) throw Error("unattained vector");
      if (frontier.some(t=>t!==q && dominates(t,q[4]))) throw Error("nonmaximal vector");
    }
    for (let r=0; r<p; r++) if (!frontier.some(q=>dominates(q,r))) throw Error("uncovered residue");
    results.push({phases:[j,k],distinct_count_vectors:witness.size,frontier});
  }
  return {prime:p,D,support,mode,exact_period:period,mask:7,results};
}

function compareFour(exact, ordinary, coupled) {
  const directions = [];
  function gcd(a,b) { return b ? gcd(b,a%b) : a; }
  for (let a=0; a<=3; a++) for (let b=0; b<=3; b++)
    for (let c=0; c<=3; c++) for (let d=0; d<=3; d++) {
      if (gcd(gcd(a,b),gcd(c,d))===1) directions.push([a,b,c,d]);
    }
  function bestWithinCap(pairs, cap, u, v) {
    let best=0;
    for (const point of pairs) {
      const [a,b]=point;
      if (u>=v) {
        const x=Math.min(a,cap);
        best=Math.max(best,u*x+v*Math.min(b,cap-x));
      } else {
        const y=Math.min(b,cap);
        best=Math.max(best,v*y+u*Math.min(a,cap-y));
      }
    }
    return best;
  }
  const reports=[];
  for (let idx=0; idx<exact.results.length; idx++) {
    const {phases,frontier}=exact.results[idx], [j,k]=phases;
    const pairsJ=ordinary.phases[j][6][1], pairsK=ordinary.phases[k][6][1];
    const sums=coupled.masks[6].pair_frontiers[idx].points;
    const reductions=[];
    for (const w of directions) {
      const old=Math.max(...sums.map(([s,t])=>
        bestWithinCap(pairsJ,s,w[0],w[1])+bestWithinCap(pairsK,t,w[2],w[3])));
      const energy=q=>w.reduce((s,v,i)=>s+v*q[i],0);
      let best=0, witness=-1;
      for (const q of frontier) {
        const v=energy(q);if(v>best || witness<0){best=v;witness=q[4]}
      }
      if(old<best) throw Error("Invalid relaxation");
      if(old>best)reductions.push({weights:w,separate_frontiers:old,exact:best,residue:witness});
    }
    reports.push({phases,directions:directions.length,strict:reductions.length,reductions});
  }
  return {prime:exact.prime,reports};
}

const entries = load("seven-prime-fibers.json");
const ordinary = load("seven-joint-frontiers.json");
const mixed = load("seven-common-residue-frontiers.json");
const expected = load("full-mask-four-count-frontiers.json");
const summary = load("full-mask-four-count-summary.json");
let total = 0, strict = 0, points = 0;
for (let i=0; i<entries.length; i++) {
  const exact = fullFour(entries[i], {fibonacciTable, fastFib, dimensions, primeDivisors});
  if (JSON.stringify(exact) !== JSON.stringify(expected[i])) throw Error("Full vector mismatch");
  const comparison = compareFour(exact,ordinary[i],mixed[i]);
  for (let j=0; j<3; j++) {
    const record=comparison.reports[j], stored=summary.primes[i].by_phase[j];
    const largest=record.reductions.reduce((a,b) =>
      !a || b.separate_frontiers-b.exact > a.separate_frontiers-a.exact ? b : a,null);
    if (record.strict!==stored.strict || record.directions!==stored.directions ||
        JSON.stringify(largest)!==JSON.stringify(stored.maximum_absolute_gain)) throw Error("Direction mismatch");
    total += record.directions;
    strict += record.strict;
    points += exact.results[j].frontier.length;
  }
  process.stdout.write("Verified all four-count vectors for "+exact.prime+"\n");
}
if (total!==summary.directional_comparisons || strict!==summary.strict_directional_comparisons ||
    points!==summary.undominated_vectors) throw Error("Aggregate mismatch");
