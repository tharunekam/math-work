'use strict';

// A linear seed over an irreducible phase field maps into any good finite
// residue field. Distinct sites retain separate record IDs after reduction.
const fs = require('node:fs');
const { fourSeedPencil } = require('./four-seed-pencil.js');

function maxOrder(marked, candidates, distance) {
  const points = marked.concat(candidates);
  const labels = points.map((p, i) => points.slice(0, i).map(q => distance(p, q)));
  const M = marked.length, hues = new Set(labels.slice(0, M).flat());
  let maximum = M;
  function extend(chosen, start, palette) {
    maximum = Math.max(maximum, chosen.length);
    for (let i = start; i < points.length; i++) {
      if (chosen.length + points.length - i <= maximum) break;
      const next = new Set(palette);
      for (const j of chosen) next.add(labels[i][j]);
      if (next.size <= 8) extend(chosen.concat(i), i + 1, next);
    }
  }
  extend(Array.from({ length: M }, (_, i) => i), M, hues);
  return maximum;
}

function largeMultiplicities(marked,candidates,metric) {
  const points=marked.concat(candidates), totals=new Map();
  const edges=points.map((x,i)=>points.slice(0,i).map(y=>metric(x,y)));
  const initial=Array.from({length:marked.length},(_,i)=>i);
  const tally=new Map();
  for (const i of initial) for (const k of edges[i]) tally.set(k,1+(tally.get(k)||0));
  function check(chosen,start,freq) {
    if (chosen.length>=17) {
      const rare=Array.from(freq.values()).filter(c=>c<=chosen.length).length;
      const key=[chosen.length,rare].join(',');
      totals.set(key,1+(totals.get(key)||0));
    }
    for (let i=start; i<points.length && chosen.length+points.length-i>=17; i++) {
      const next=new Map(freq);
      for (const j of chosen) {
        const d=edges[i][j];
        next.set(d,1+(next.get(d)||0));
      }
      if(next.size<=8) check(chosen.concat(i),i+1,next);
    }
  }
  check(initial,marked.length,tally);
  return Array.from(totals,([k,n])=>[...k.split(',').map(Number),n]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
}

function prime(q) {
  for (let z = 2; z * z <= q; z++) if (q % z === 0) return false;
  return q > 1;
}

function gradeAP(B, source, field, atom) {
  if (atom.p.length !== 2 || field.wild.length >= 10) throw Error('nonlinear or unrestricted seed fiber');
  const f = field.f.map(BigInt), [h, k] = atom.p.map(a => a.map(BigInt));
  for (const P of [1009, 2017, 2521, 3361, 5041, 7561, 10081, 15121, 20161, 32761, 65521, 65537]) {
    if (!prime(P)) continue;
    const m = a => (a % P + P) % P;
    const c = a => m(Number(BigInt(a) % BigInt(P)));
    const ev = (q, t) => q.reduceRight((a, z) => m(a*t + c(z)), 0);
    function power(a, n) {
      n = mExponent(n);
      let r = 1;
      while (n) { if (n % 2) r = m(r*a); a = m(a*a); n = Math.floor(n/2); }
      return r;
    }
    function mExponent(n) { return ((n % (P-1)) + P-1) % (P-1); }
    const scale = c(source.scale);
    if (!scale) continue;
    for (let t = 1; t < P; t++) {
      if (ev(f, t)) continue;
      const a = ev(h,t), b = ev(k,t);
      if (!a || !b) continue;
      const u = m(t*power(scale,-1)), v = m(-a*power(b,-1));
      const cache = new Map();
      function value(poly) {
        let sum = 0;
        for (const [index, coeff] of poly) {
          if (!cache.has(index)) {
            const [i,j] = B.K.unpack(index);
            cache.set(index, m(power(u,i)*power(v,j)));
          }
          sum = m(sum + c(coeff)*cache.get(index));
        }
        return sum;
      }
      const hues = new Set(B.L.map(value));
      if (hues.size !== B.n || hues.has(0)) continue;
      const marked = B.points.map(p => p.map(value)), extra = [[0,0]];
      let good = true;
      for (const id of atom.ids) {
        const [x,y,d] = B.build(id).coord.map(value);
        if (!d) { good = false; break; }
        const inv = power(d,-1);
        extra.push([m(x*inv),m(y*inv)]);
      }
      if (!good) continue;
      const metric=(x,y) => m((x[0]-y[0])*(x[1]-y[1]));
      const maximum = maxOrder(marked, extra, metric);
      const receipt={ prime: P, scaledPhase: t, seed: v, records: atom.ids.length, maximum };
      if (maximum < 17) return receipt;
      const large=largeMultiplicities(marked,extra,metric);
      if(large.every(([,rare])=>rare>=2)) return {...receipt,large};
    }
  }
  throw Error('no good residue proves this seed has order below 17');
}

if (require.main === module) {
  const d = JSON.parse(fs.readFileSync(process.argv[2]));
  const B = fourSeedPencil(require('./cover-4.json').terminal[1], d.chart, false, d.merge || null);
  const grades = [];
  for (const row of d.results) for (const field of row.eligible) {
    if (field.wild.length >= 10) throw Error('unrestricted fiber');
    for (const atom of field.atoms) grades.push({
      phase: row.phasePolynomial, seedPolynomial: atom.p, ...gradeAP(B,row,field,atom),
    });
  }
  console.log(JSON.stringify({ chart: d.chart, grades }));
}
module.exports = { maxOrder, largeMultiplicities, gradeAP };

