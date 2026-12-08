"use strict";
const assert = require("node:assert/strict");
const {fixedPolynomial, variablePolynomial} = require("./two-affine.cjs");
const {binarySource} = require("./binary-semiprime.cjs");
const {boundedTipValuations} = require("./tip-valuations.cjs");
const {charges} = require("./two-spare-rows.cjs");

function ordinary(r, low, oldTips, q) {
  const factor = BigInt(r.d);
  const step = 39936n, T = (1n << 70n) - 1n, P = (1n << 75n) - 1n;
  const V = (1n << 163n) - 1n, H = 1n << 400n;
  const known = [...low, q.q], tips = [...oldTips.filter(s => !q.tips.includes(s)), q.q];
  let a = 4194304n, b = 4196191n;
  for (const p of known.map(BigInt)) { a *= p + 1n; b *= p; }
  if (a >= b) return {q:q.q,skip:"strict"};
  let [lo,hi] = r.range.map(BigInt);
  const minimum = b / (factor * (b-a)) + 1n;
  if (minimum > lo) lo = minimum + (13313n - minimum % step + step) % step;
  if (lo > hi) return {q:q.q,skip:"affine strict"};
  // 18 old names, one new name and one known direct factor leave 12 slots.
  // Even counting this new name as a possible T75 distinguished prime,
  // four others must reach T75 independently of the separate T163 one.
  const left = a * (H+1n)**5n * (V+1n) * (P+1n)**4n * (T+1n)**7n;
  const right = b * H**5n * V * P**4n * T**7n;
  const highAllows = x => left * (factor*x) * (x*x+1n) >= right*(factor*x-1n)*x*x;
  if (!highAllows(lo)) return {q:q.q,skip:"whole abundance"};
  if (!highAllows(hi)) {
    let a = 0n, b = (hi-lo)/step;
    while (a+1n < b) {
      const mid = (a+b)/2n;
      if (highAllows(lo+step*mid)) a=mid; else b=mid;
    }
    hi = lo+step*a;
  }
  const B=3329-989-charges(known).v, val=boundedTipValuations(tips), m=val.map(z=>z.max);
  assert(val.every(z => !z.zeros));
  assert(B-8-127-Math.max(...m)>1523 && B-8-Math.max(...m)-1523>=128 && B-8-m[0]-m[1]>1523);
  const fixed=[13313,39937].map(b=>fixedPolynomial(tips,r.d,1,null,"none",lo,hi,b));
  const variable=variablePolynomial(tips,r.d,1,null,false,lo,hi);
  const C=[null,r.d].map(d=>binarySource(tips,d,61,62,0,16,[lo,hi]));
  assert([...fixed,...variable,...C].every(z=>!z.kept.length));
  return {q:q.q,range:[String(lo),String(hi)],tips,B,m,fixed,variable,C};
}
module.exports={ordinary};
