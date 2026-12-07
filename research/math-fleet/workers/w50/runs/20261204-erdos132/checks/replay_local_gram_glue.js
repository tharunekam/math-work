'use strict';
// Exhaustive independent comparison: explicit outer products vs restrictions,
// with no assumed symmetry in the local checker; matrices enumerated symmetric.
const assert = require('node:assert/strict');
const mod=(x,p)=>(x%p+p)%p;
const comb=(n,k,s=0)=>k===0?[[]]:Array.from({length:n-s},(_,i)=>i+s).flatMap(i=>comb(n,k-1,i+1).map(a=>[i,...a]));
const cells=n=>Array.from({length:n},(_,i)=>Array.from({length:n-i},(_,j)=>[i,i+j])).flat();
const key=(G,ids)=>ids.flatMap((i,k)=>ids.slice(k).map(j=>G[i][j])).join(',');
function factors(n,p) {
  const set=new Set(), y=Array(n).fill(0);
  function walk(k) {
    if(k===n){set.add(cells(n).map(([i,j])=>mod(y[i]*y[j],p)).join(','));return;}
    for(let a=0;a<p;a++){y[k]=a;walk(k+1);}
  }
  walk(0);return set;
}
const records=[];
for(const [n,p] of [[3,3],[3,5],[3,7],[4,3]]) {
  const f=factors(n,p), f3=factors(3,p), f2=factors(2,p), ids=Array.from({length:n},(_,i)=>i);
  const triples=comb(n,3),pairs=comb(n,2),edges=cells(n), G=Array.from({length:n},()=>Array(n).fill(0));
  let tables=0,global=0,pairFalsePositives=0,localComparisons=0;
  function walk(k) {
    if(k===edges.length){
      tables++;const direct=f.has(key(G,ids));
      const local=triples.every(t=>{localComparisons++;return f3.has(key(G,t));});
      assert.equal(local,direct);
      const pair=pairs.every(t=>f2.has(key(G,t)));
      if(pair&&!direct)pairFalsePositives++;
      if(direct)global++;
      return;
    }
    const [i,j]=edges[k];for(let a=0;a<p;a++){G[i][j]=G[j][i]=a;walk(k+1);}
  }
  walk(0);records.push({n,p,tables,global,pairFalsePositives,localComparisons});
}
// Exact rational/integer witness: anchors (0,0),(1,0), three x-marks
// 2,3,4 and heights of magnitude 1. All pairs demand opposite signs.
const x=[0,1,2,3,4],G=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>i<2||j<2?0:i===j?1:-1));
const D=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>(x[i]-x[j])**2+G[i][i]+G[j][j]-2*G[i][j]));
let anchoredPairs=0,anchoredComparisons=0;
for(const [i,j] of [[2,3],[2,4],[3,4]]){
  const v=[0,1,i,j], y=Array(5).fill(0);y[i]=1;y[j]=-1;
  for(const a of v)for(const b of v){assert.equal((x[a]-x[b])**2+(y[a]-y[b])**2,D[a][b]);anchoredComparisons++;}
  anchoredPairs++;
}
let globalRealizations=0;
for(let mask=0;mask<8;mask++){
  const y=[0,0,...[0,1,2].map(k=>(mask>>k)&1?1:-1)];
  if(D.every((row,i)=>row.every((d,j)=>d===(x[i]-x[j])**2+(y[i]-y[j])**2)))globalRealizations++;
}
assert.equal(globalRealizations,0);
const output={records,exhaustiveTables:records.reduce((a,b)=>a+b.tables,0),pairFalsePositives:records.reduce((a,b)=>a+b.pairFalsePositives,0),localComparisons:records.reduce((a,b)=>a+b.localComparisons,0),anchoredPairs,anchoredComparisons,globalRealizations,integerWitnessTable:D,failures:0};
console.log(JSON.stringify(output,null,2));
