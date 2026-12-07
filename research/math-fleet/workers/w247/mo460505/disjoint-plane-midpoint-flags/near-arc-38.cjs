'use strict';
const assert=require('node:assert/strict');
const w=require('./near-arc-38.json');
const range=n=>Array.from({length:n},(_,i)=>i);
const pair=(x,y)=>66*Math.min(x,y)+Math.max(x,y);
const base=[...w.zeroBlocks,w.twoBlock,...w.threeBlocks],all=[...base,...w.fourBlocks];
const partialPairs=new Set();
for(const block of base)for(const x of block)for(const y of block)if(x<y){
  assert.ok(!partialPairs.has(pair(x,y)));partialPairs.add(pair(x,y));
}
const selected=range(38).map(i=>i+28),comp=range(28);
const counts=range(5).map(()=>0),rep=range(66).map(()=>0),pairs=new Map();
for(const b of all){
  assert.equal(b.length,6);assert.equal(new Set(b).size,6);counts[b.filter(x=>x>=28).length]++;
  for(const x of b){assert.ok(x>=0&&x<66);rep[x]++;for(const y of b)if(x<y)pairs.set(pair(x,y),1+(pairs.get(pair(x,y))||0));}
}
assert.ok(rep.every(t=>t===13));
assert.deepEqual(counts,[13,0,1,24,105]);
const hist={};
for(let i=0;i<66;i++)for(let j=i+1;j<66;j++){
  const f=pairs.get(pair(i,j))||0;
  if(i<28||j>=64)assert.equal(f,1);if(i>=28)hist[f]=(hist[f]||0)+1;
}
assert.deepEqual(hist,{"0":208,"1":333,"2":122,"3":34,"4":6});
const td=comp.map(v=>w.zeroBlocks.flatMap((b,i)=>b.includes(v)?[i]:[]));
const degrees=range(4).map(k=>td.filter(v=>v.length===k).length);assert.deepEqual(degrees,[0,2,2,24]);
const triangles=td.filter(r=>r.length===3),leave=[];
for(let j=0;j<13;j++)for(let i=0;i<j;i++)if(!triangles.some(t=>t.includes(i)&&t.includes(j)))leave.push([i,j]);
assert.deepEqual(leave,[[0,1],[1,2],[2,3],[3,4],[0,5],[4,5]]);
// The array below is 156 times the normalized Schur complement on the 38 prescribed columns.
const A=base.map((u,i)=>base.map((v,j)=>BigInt((i===j?156:0)+6-13*u.filter(x=>v.includes(x)).length)));
let prev=1n;
for(let i=0;i<37;i++){const pivot=A[i][i];assert.ok(pivot>0n);
  for(let j=i+1;j<38;j++)for(let k=i+1;k<38;k++){
    const n=A[j][k]*pivot-A[j][i]*A[i][k];assert.equal(n%prev,0n);A[j][k]=n/prev;
  }prev=pivot;
}
assert.equal(A[37][37],0n);
const profiles=[];
for(let n2=0;n2<=19;n2++)for(let n3=0;n3<=25;n3++){
  const n4=(13*38-2*n2-3*n3)/4,n0=143-n2-n3-n4;
  if(Number.isInteger(n4)&&4*n2+3*n3===76)profiles.push([n2,n3,n4,n0]);
}
assert.deepEqual(profiles,[[1,24,105,13],[7,16,108,12],[13,8,111,11],[19,0,114,10]]);
const punctures=[];
for(let h0=0;h0<=2;h0++)for(let h1=0;h1<=3;h1++){
  const h2=6-3*h0-2*h1;if(h2<0)continue;const h3=28-h0-h1-h2;
  punctures.push({coreDegrees:[h0,h1,h2,h3],disjointFullBlockPairs:78-h2-3*h3,missingDualPairs:78-3*h3});
}
console.log(JSON.stringify({all38ArcProfiles:profiles,thirteenFullBlockProfiles:punctures,
  packedBlocks:base.length,distinctPairsInPacking:partialPairs.size,remainingFourBlocks:w.fourBlocks.length,
  verifiedExteriorOrMixedPairs:378+28*38,verifiedCompletePencils:[64,65],interiorPairMultiplicities:hist,pointDegrees:[...new Set(rep)],
  fullBlockDegrees:degrees,chordlessSixCycleLeave:leave,positiveLeadingPrincipalMinors:37,
  finalNonzeroPrincipalMinor:prev.toString(),lastDeterminant:0},null,2));
