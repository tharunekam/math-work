'use strict';
const {templateSieve}=require('./projective-template-length-sieve.cjs');
const {terminalWordPolynomials}=require('./terminal-rotation-word-polynomials.cjs');
const expected=require('./borel-census/projective-template-receipt.json');
const assert=require('node:assert/strict');
function verifyTemplates(solve){
 let checked=0,lifts=0,rows=[];
 for(const n of [3,4,5,7,8,9,11,13,15,17,21,25,29,31]){
  const mod=x=>(x%n+n)%n,pack=g=>g.reduce((a,b)=>a*n+b,0),id=[1,0,0,1],seen=new Map([[pack(id),0]]),queue=[id],depth=[0],ways=[1n];
  for(let i=0;i<queue.length;i++){const [a,b,c,d]=queue[i],h=depth[i]+1;
   for(const g of [[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c],[a,mod(a+b),c,mod(c+d)],[a,mod(b-a),c,mod(d-c)]]){
    const k=pack(g);let j=seen.get(k);if(j===undefined){j=queue.length;seen.set(k,j);queue.push(g);depth.push(h);ways.push(0n);}if(h===depth[j])ways[j]+=ways[i];
   }
  }
  let local=0;
  for(let m=2;m<=8;m++)for(let u=0;u<n;u++)if((m*u*u-1)%n===0)for(const L of [[0,m,-1,0],[1,0,1,m],[1,-1,1,m-1],[-1,-m-1,1,1]]){
   const g=L.map(v=>mod(u*v));if(g[2]===0&&g[0]===g[3]&&(g[0]===1||g[0]===n-1))continue;
   const j=seen.get(pack(g)),r=solve(n,m,L,u,depth[j]);if(r.distance!==depth[j]||r.literalWordsToSignedTarget!==String(ways[j]))throw Error('signed BFS discrepancy: '+[n,m,u,L,depth[j],ways[j],r.distance,r.literalWordsToSignedTarget]);
   local++;checked++;lifts+=r.winning.length;
  }
  rows.push([n,queue.length,local]);
 }
 return {checks:checked,winningIntegralLifts:lifts,rows};
}
const direct=verifyTemplates(templateSieve);
assert.deepStrictEqual(direct,expected.smallLevelDirectChecks);
console.log('Complete physical controls',direct.checks,'winning integral lifts',direct.winningIntegralLifts);
for(const w of expected.templates){const curr=templateSieve(w.n,w.m,w.L,w.u,w.cap);assert.deepStrictEqual(curr,w);}
const mid=terminalWordPolynomials(1511,52,expected.physicalTerminals,true);
assert.deepStrictEqual(mid,expected.midpoints);
for(const r of expected.templates){const P=r.L.map(v=>(r.u*v%r.n+r.n)%r.n),Q=P.map(v=>(r.n-v)%r.n);const w=mid.projectiveTargets.find(x=>[P,Q].some(g=>g.every((v,i)=>v===x.g[i])));assert.equal(w.h,r.distance);assert.equal(w.projectiveGeodesics,r.projectiveWords);assert.equal(w.literalGeodesicsToOneSign,r.literalWordsToSignedTarget);}
console.log('All four 1511 templates and all 26 word histograms agree');
if(process.argv.includes('--all'))for(const group of expected.sevenPowerTemplates)for(const e of group){const x=templateSieve(e.n,e.m,e.L,e.u,e.cap);assert.deepStrictEqual(x,e);console.log('7-power verified',e.n,e.L,e.distance);}
