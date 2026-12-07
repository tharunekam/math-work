import assert from "node:assert/strict";
import {prepareBorel,sixth} from "./borel-chart-kernel.mjs";
function baseline(n){
 const md=x=>(x%n+n)%n,E=(a,b,c,d)=>((a*n+b)*n+c)*n+d,canon=(a,b,c,d)=>Math.min(E(md(a),md(b),md(c),md(d)),E(md(-a),md(-b),md(-c),md(-d)));
 const root=canon(1,0,0,1),ages=new Map([[root,0]]),queue=[root];
 for(let k=0;k<queue.length;k++){
  let x=queue[k];const h=ages.get(x)+1,d=x%n;x=(x-d)/n;const c=x%n;x=(x-c)/n;const b=x%n,a=(x-b)/n;
  for(const y of [canon(b,-a,d,-c),canon(a,b+a,c,d+c),canon(a,b-a,c,d-c)])if(!ages.has(y)){ages.set(y,h);queue.push(y);}
 }
 return {ages,canon};
}
let checked=0;
for(let n=2;n<=35;n++){
 const oracle=baseline(n),M=15;
 for(const [L,R] of [[[1,0,0,1],[1,0,0,1]],[[1,-1,1,0],[0,1,-1,2]],[[0,-1,1,0],[0,-1,1,0]]]){
  const pre=prepareBorel(n,R,M),{g}=pre,q=pre.query(L);
  for(let j=0;j<g.canonical.length;j++)for(let b=0;b<n;b++){
   const u=g.canonical[j],t=g.inverse[u],a=L[0]*t,B=L[0]*b+L[1]*u,c=L[2]*t,d=L[2]*b+L[3]*u;
   const key=oracle.canon(a*R[0]+B*R[2],a*R[1]+B*R[3],c*R[0]+d*R[2],c*R[1]+d*R[3]);
   assert.equal(q.out[j*n+b],Math.min(M+1,oracle.ages.get(key)));checked++;
  }
 }
}
assert.equal(checked,13632);
const results=[];
for(const [n,D,min,k,v] of [[1029,48,1022974,74,1026222],[1151,49,1324880,49,1346354],[1169,49,1682534,61,1700562]]){
 if(process.argv[2]&&process.argv[2]!==String(n))continue;
 const q=sixth(n,D,min);assert.equal(q.charts.length,k);assert.equal(q.sum,v);results.push([n,k,v,min]);
}
console.log(JSON.stringify({small_exact_coordinates:checked,signed_sixth:results}));
