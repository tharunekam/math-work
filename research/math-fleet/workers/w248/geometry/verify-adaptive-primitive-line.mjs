import assert from "node:assert/strict";
import {cyclicCostJoin,adaptiveLine,joinLine} from "./primitive-line-kernel.mjs";
let rows=0,coordinates=0;
for(let n=2;n<=60;n++)for(let t=0;t<8;t++){
 const a=[],b=[];
 for(let i=0;i<n;i++){
  if((i*i+13*t+3*i)%11>t%5)a.push([i,(i*i+4*t+i)%9]);
  if((3*i*i+4*t*i+8)%13<4+t)b.push([i,(2*i*i+i+t)%11]);
 }
 assert.deepEqual(cyclicCostJoin(n,16,a,b,false),cyclicCostJoin(n,16,a,b,true));rows++;coordinates+=n;
}
let chartQueries=0,forcedDense=0;
for(const n of [2,3,4,5,9,12,17,23,31,45,61,73,90]){
 const M=Math.min(26,Math.max(9,Math.floor(n/3))),L=[-1,-1,1,0],R=[0,1,-1,2];
 const q=joinLine(n,L,R,M),a=adaptiveLine(n,L,R,M),v=adaptiveLine(n,L,R,M,"dense");
 assert.deepEqual(q.tab,a.ans);assert.deepEqual(q.tab,v.ans);chartQueries+=n;forcedDense+=v.totalDense;
}
const genuinelyMixed=[];
for(const [n,M] of [[47,40],[61,42]]){
 const I=[1,0,0,1],q=joinLine(n,I,I,M),a=adaptiveLine(n,I,I,M);
 assert.deepEqual(q.tab,a.ans);assert(a.totalDense>0&&a.totalSparse>0);
 genuinelyMixed.push([n,M,a.totalDense,a.totalSparse]);
}
assert.deepEqual(genuinelyMixed,[[47,40,130,974],[61,42,264,1594]]);
console.log(JSON.stringify({rowPairs:rows,independentCoordinates:coordinates,chartQueries,forcedDense,genuinelyMixed}));
