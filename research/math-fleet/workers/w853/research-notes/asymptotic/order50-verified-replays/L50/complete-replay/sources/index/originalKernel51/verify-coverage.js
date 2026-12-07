"use strict";
const assert=require('node:assert/strict');
const load=p=>require('./'+p);
const map=load('coverage-map.json'),summary=load('coverage.json');
assert.equal(summary.order,51);
assert.equal(map.length,70);
assert.deepEqual(map.map(r=>r[0]),Array.from({length:70},(_,i)=>2*i+2));
const want=BigInt(summary.knownNaturalUpperTimes1e12);
for(const [L,mode,path] of map){
 const r=load(path);
 if(mode==='coarse'||mode==='local'){
  const row=r.find(x=>x.L===L);assert.equal(row.method,mode);assert(row.gap>0);
 }else if(mode==='same-box'){
  const row=r.rows.find(x=>x.L===L);assert.equal(row.graphThresholdsByteEqualToThird,true);
  const old=load('kernel-modules-and-derived.json').data['repairs.json'].find(t=>t.L===L);
  assert.deepEqual(load('prior-'+L+'.json').cuts,old.cuts);assert.equal(old.receipt.unproved,0);assert.equal(old.receipt.seen,0);
 }else if(mode==='subset'){
  const row=r.find(x=>x.L===L);assert(row.priorCount>=0);assert(row.coveringIndices.every(i=>Number.isInteger(i)&&i>=0));
 }else if(mode==='native-terminal'){
  const row=r.rows.find(x=>x.L===L);assert.equal(row.unfinished,false);assert.equal(row.unproved,0);
  assert.equal(row.uncompressedSha256.length,64);assert(256n*51n*51n*BigInt(row.minimumOfTestedTimes1e7)>BigInt(L)*10000000n);
 }else if(mode==='portable-terminal'){
  const row=r.find(x=>x.L===L);assert.equal(row.failed,0);assert(row.leaves>0);
  assert.equal(row.leaves,row.anchorCounts.reduce((a,b)=>a+b,0));
  assert(256n*51n*51n*BigInt(row.minValue)>BigInt(L)*10000000n);
 }else{
  assert.equal(r.L,L);assert.equal(r.N,51);assert.equal(r.joined,true);assert.equal(r.upper,Number(want));
  let t=0;
  for(const [lo,hi,bound,,pass] of r.cells){assert.equal(lo,t);assert(hi>lo);assert(pass);assert(BigInt(bound)*100000n>want);t=hi;}
  assert.equal(t,642088);
 }
}
const continuation=load('preceding-continuation.json');let t=54;
for(const [q1,q0,,,floor] of continuation.rows){assert.equal(q0,t);assert(q1>q0);assert(BigInt(floor)>want);t=q1;}
assert.equal(t,126);
assert(140n*1000n<54n*51n*51n&&142n*1000n>54n*51n*51n);
const st=load('preceding-static.json'),lad=load('preceding-reflection-ladder.json');
for(const row of [...st.shelves].reverse()){assert.equal(row.lo,t);assert(row.cap>t);t=row.cap;}
assert.equal(t,180);assert.equal(lad.n,51);assert.equal(lad.finalThreshold,468);
assert(BigInt(lad.finalThreshold)*1000n<=BigInt(t)*51n*51n);
console.log('order 51: all 70 even finite energies and the continuous handoff accounted for');
