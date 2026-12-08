'use strict';
const assert = require('node:assert/strict');
const V = Array.from({length:17},(_,i) => i);
const mod = x => ((x%17)+17)%17;
const powers = V.map(x => Array.from({length:17},(_,j) => {
  let v=1; for(let i=0;i<j;i++) v=mod(v*x); return v;
}));
const inv = V.map(x => V.find(y => mod(x*y)===1));
function rank(matrix) {
  const a=matrix.map(row => row.slice());
  let h=0;
  for(let j=0;j<a[0].length && h<a.length;j++) {
    let i=h; while(i<a.length && a[i][j]===0) i++;
    if(i===a.length) continue;
    [a[h],a[i]]=[a[i],a[h]];
    const u=inv[a[h][j]];
    for(i=h+1;i<a.length;i++) if(a[i][j]) {
      const q=mod(u*a[i][j]);
      for(let k=j;k<a[i].length;k++) a[i][k]=mod(a[i][k]-q*a[h][k]);
    }
    h++;
  }
  return h;
}
function product(a,b) {
  return a.map(row => b[0].map((_,j) => mod(row.reduce((v,x,i) => v+x*b[i][j],0))));
}
const Q = new Set([1,2,4,8,9,13,15,16]);
const B = V.map(i => V.map(j => Number(Q.has(mod(i-j)))+9*Number(i===j)));
for(const i of V) for(const j of V)
  assert.equal(B[i][j],mod(9*(1+powers[mod(i-j)][8])));
assert.equal(rank(B),9);
const supports = [[],...V.map(i => [i]),...V.flatMap(i => V.filter(j => i<j).map(j => [i,j]))];
const stats=Array.from({length:3},(_,s) => ({s,supports:0,baseRank:9+s,
  momentDimension:15-2*s,momentKernelDimension:2+2*s,widthTests:0,
  widthAtMost11:0,rankPreservingTests:0,nonzeroHankelExamples:0}));
let seed=0x7f0019;
function rand(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%17;}
for(const S of supports) {
  const s=S.length,row=stats[s],n=8-s;
  row.supports++;
  const Qs=V.map(x => S.reduce((v,i) => mod(v*(x-i)),1));
  const K=V.map(i => Array.from({length:n},(_,j) => mod(Qs[i]*powers[i][j])));
  const M=B.map((r,i) => r.map((x,j) => mod(x+(i===j && S.includes(i) ? 1+(3*i+5)%16 : 0))));
  assert.equal(rank(M),9+s);
  assert.equal(rank(K),n);
  assert.ok(product(M,K).flat().every(v => v===0));
  const moment=Array.from({length:2*n-1},(_,j) => V.map(x => mod(Qs[x]**2*powers[x][j])));
  assert.equal(rank(moment),2*n-1);
  for(let test=0;test<14;test++) {
    const numerator=Array.from({length:s+2},() => rand());
    let e=V.map(i => Qs[i] ? mod(inv[Qs[i]]*numerator.reduce((v,x,j) =>
      v+x*powers[i][j],0)) : rand());
    if(test%3===1) {
      const outside=V.filter(i => !S.includes(i)), count=test%4;
      for(let j=0;j<count;j++) {
        const i=outside[(j+test)%outside.length];
        e[i]=mod(e[i]+1);
      }
    }
    if(test%3===2) e=V.map(() => rand());
    const m=moment.map(r => mod(r.reduce((v,x,i) => v+x*e[i],0)));
    const H=Array.from({length:n},(_,i) => Array.from({length:n},(_,j) => m[i+j]));
    const hr=rank(H);
    if(test%3===0) { assert.equal(hr,0); row.rankPreservingTests++; }
    if(hr) row.nonzeroHankelExamples++;
    const zeros=V.map(() => 0);
    const lifted=M.map(r => r.concat(zeros)).concat(M.map((r,i) =>
      V.map(j => i===j ? e[i] : 0).concat(r)));
    const fieldImageDimension=rank(lifted);
    assert.equal(fieldImageDimension,2*(9+s)+hr);
    const width=fieldImageDimension-(9+s);
    if(width<=11) row.widthAtMost11++;
    row.widthTests++;
  }
}
// An independent exhaustive control of the published finite Hankel count.
// An m-by-m Hankel has 2m-1 parameters. Compute every spectrum for these
// small fields, using ordinary prime-field row operations instead of a formula.
function smallHankel(n,q) {
  const m=2*n-1, count=Array(n+1).fill(0);
  const fix=x=>(x%q+q)%q;
  for(let code=0;code<q**m;code++) {
    let v=code;const xs=[];
    for(let i=0;i<m;i++) { xs.push(v%q);v=Math.floor(v/q); }
    const a=Array.from({length:n},(_,i) => xs.slice(i,i+n));
    let h=0;
    for(let j=0;j<n && h<n;j++) {
      let i=h; while(i<n && !a[i][j]) i++;
      if(i===n) continue;
      [a[h],a[i]]=[a[i],a[h]];
      for(i=h+1;i<n;i++) if(a[i][j]) {
        const p=a[h][j],v=a[i][j];
        for(let k=j;k<n;k++) a[i][k]=fix(p*a[i][k]-v*a[h][k]);
      }
      h++;
    }
    count[h]++;
  }
  for(let r=0;r<n;r++) assert.equal(count.slice(0,r+1).reduce((a,b)=>a+b,0),q**(2*r));
  return {n,q,spectrum:count};
}
const checks=[[3,2],[4,2],[6,2],[8,2],[3,3],[4,3],[3,5]].map(([n,q])=>smallHankel(n,q));
const q=17n, residueCounts=[1n,17n*(q-1n),136n*(q-1n)**2n];
const rankCapJets=residueCounts.map(x=>(x*q**6n).toString());
const arcJetsPerTuple=[1n+17n*(q-1n)+136n*(q-1n)**2n,q*(1n+16n*(q-1n)),q*q];
console.log(JSON.stringify({prime:17,window:'dual numbers, characteristic seventeen',
  supports:stats,nativeRankComparisons:stats.reduce((t,x)=>t+x.widthTests,0),
  independentHankelSpectra:checks,perResidueRankCapJets:(q**6n).toString(),
  rankCapJetsGroupedByResidueRank:rankCapJets,
  infiniteArcFirstJetsPerResidue:arcJetsPerTuple.map(String)},null,2));
