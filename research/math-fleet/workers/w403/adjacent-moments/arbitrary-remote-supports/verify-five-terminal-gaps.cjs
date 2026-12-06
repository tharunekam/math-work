'use strict';
const {hybridBonus,qphases} = require('./verify-fifth-speed.cjs');
const {fixedPrefixes} = require('./verify-terminal-growth.cjs');
const earlier = require('./five-wide-check.json');

function replay(onRow, choose = () => true) {
  const bases = new Map();
  for (const g of [2,3]) for (let A=4; A<=31; A++) for (const smallOrd of [true,false]) {
    if (smallOrd && A%2===0) continue;
    bases.set([g,A,smallOrd].join('/'),fixedPrefixes(A,g,smallOrd,41));
  }
  const all = [];
  const cases=[...earlier.zeroFixedPrefix,...earlier.newWide.filter(row=>row.D>76)].filter(choose);
  for (const row of cases) {
    const v=row.v, maxD=Math.min(76,row.D);
    const zero = row.D === maxD ? row :
        earlier.degree76.find(r=>r.v.join()===v.join());
    if (!zero || zero.D!==maxD) throw Error('missing zero-mask certificate');
    const phases=qphases(v);
    const known=phases.map(p=>{
      const trace=zero.phases.find(r=>r[0][0]===p[0] && r[0][1]===p[1]);
      if (!trace) throw Error('missing phase');
      return [{mod:1n<<BigInt(2*trace[1]+1),C:0n,B:0n}];
    });
    let cached=0,calls=0,states=0,maxBits=0;
    for (const [order,base] of bases) {
      const [C,B]=base;
      for (let i=0;i<phases.length;i++) {
        if (known[i].some(same => (C-same.C)%same.mod===0n && (B-same.B)%same.mod===0n)) {
          cached++;
          continue;
        }
        const check=hybridBonus(v,maxD,phases[i],4200,20,true,base);
        if (!check.closed) throw Error('unclosed '+JSON.stringify({v,maxD,order,phase:phases[i]}));
        const width=2*check.ledger.length+1, mod=1n<<BigInt(width);
        calls++;
        maxBits=Math.max(maxBits,width);
        states+=check.ledger.reduce((n,r)=>n+r[1],0);
        known[i].push({mod,C,B});
      }
    }
    const result={v,D:maxD,algebraic:28,prescribed:bases.size,phases:phases.length,cached,calls,states,maxBits};
    if (cached+calls!==bases.size*phases.length || bases.size!==84) throw Error('coverage');
    all.push(result);
    if (onRow) onRow(result);
  }
  return {spectra:all.length,totalOrderOrientations:112*all.length,
    ternaryExclusions:28*all.length,systems:all.reduce((n,r)=>n+r.states,0),
    solves:all.reduce((n,r)=>n+r.calls,0),cachedPhases:all.reduce((n,r)=>n+r.cached,0),
    maxFixedMaskBits:Math.max(...all.map(r=>r.maxBits)),rows:all};
}
module.exports={replay};
if (require.main===module) {
  const actual=replay();
  const expected=require('./five-terminal-gaps-check.json');
  if (JSON.stringify(actual)!==JSON.stringify(expected)) throw Error('terminal-gap ledger mismatch');
  const {rows,...summary}=actual;
  console.log(JSON.stringify(summary,null,2));
}
