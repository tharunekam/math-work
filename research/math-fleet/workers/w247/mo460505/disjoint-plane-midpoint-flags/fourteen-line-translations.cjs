'use strict';
const assert = require('node:assert/strict');
const {models} = require('./pasch-cone-fillings.cjs');
const popcount = n => { let s=0; while (n) { n &= n-1; s++; } return s; };
const points=Array.from({length:13},(_,i)=>i);

function verify(model) {
  let minCut=15, maxApex=0, maxAtApex=0, tested=0;
  const cuts={}, totalOpp=Array(13).fill(0);
  for (let h=0;h<model.lines.length;h++) {
    const L=model.lines[h];
    for (let k=0;k<h;k++) {
      const K=model.lines[k];
      if (K.some(x=>L.includes(x))) continue;
      const apex=points.filter(p=>L.every(x=>K.includes(model.op[p][x])));
      maxApex=Math.max(maxApex,apex.length);
      for(const p of apex) totalOpp[p]++;
    }
    const E=points.filter(x=>!L.includes(x)), edges=[];
    for(let i=0;i<10;i++)for(let j=0;j<i;j++)
      if(L.includes(model.op[E[i]][E[j]]))edges.push((1<<i)|(1<<j));
    assert.equal(edges.length,15);
    // The part containing vertex zero is A; the larger remaining mask is B.
    for(let A=1;A<1023;A+=2) {
      if(popcount(A)>6)continue;
      const rest=1023^A;
      for(let B=rest;B;B=(B-1)&rest) {
        const C=rest^B;
        if(!C||C>B||Math.max(popcount(B),popcount(C))>6)continue;
        const counts=[A,B,C].map(popcount).sort((a,b)=>b-a).join(',');
        const cut=edges.filter(e=>[A,B,C].every(q=>(e&q)!==e)).length;
        cuts[counts]=Math.min(cuts[counts]??15,cut);
        minCut=Math.min(minCut,cut);tested++;
      }
    }
  }
  maxAtApex=Math.max(...totalOpp);
  return {tested,minCut,cuts,maxApex,maxAtApex};
}
const results=models.map(verify);
assert.ok(results.every(o=>o.minCut>=5&&o.maxApex<=1&&o.maxAtApex<=2));
console.log(JSON.stringify(results,null,2));
