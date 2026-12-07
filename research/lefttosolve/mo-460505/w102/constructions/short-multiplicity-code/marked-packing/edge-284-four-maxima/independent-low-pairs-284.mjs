import fs from "node:fs";
import assert from "node:assert/strict";

const row = n => Array.from({length:6}, (_, i) => Math.floor(n / 3**i) % 3);
const encode = a => a.reduce((s,x,i) => s + 3**i*((x%3+3)%3),0);
const vec=Array.from({length:729},(_,i)=>row(i));
const canon = a => Math.min(encode(a),encode(a.map(x=>-x)));
const linear=(columns, coeff)=>canon(Array.from({length:6},(_,k)=>columns.reduce((n,v,i)=>n+coeff[i]*v[k],0)));
const blocks=[[0,1,4,13],[0,2,5,14],[0,3,6,7],[1,2,8,15],[1,3,9,10],[2,3,11,12]];
const required=[];
for(let h=0;h<4;h++)for(let m=4;m<19;m++)if(!blocks.some(x=>x.includes(h)&&x.includes(m)))required.push([h,m]);
const low=[13,14,15,17,18];
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)required.push([low[i],low[j]]);
required.push([16,17],[16,18]);assert.equal(required.length,48);
let classes=JSON.parse(fs.readFileSync("symmetry-284.json","utf8"));
let clean=[], excluded=0,n=0;
for(const C of classes)for(const [a,b,mult] of C.pairs){
 const labels=[...C.core,a,b];assert.equal(mult,48);
 const positive=new Set(labels),point=new Map();
 for(const [id,B] of blocks.entries()){
  const basis=B.slice(0,3).map(x=>vec[labels[x]]);
  const P=new Set(Array.from({length:26},(_,t)=>linear(basis,row(t+1).slice(0,3))));
  assert.equal(P.size,13);assert.ok(P.has(labels[B[3]]));
  for(const v of P)if(!positive.has(v)){assert.ok(!point.has(v));point.set(v,id);}
 }
 let ok=true;
 for(const [i,[u,v]] of required.entries()){
  const U=[vec[labels[u]],vec[labels[v]]];
  const L=new Set(Array.from({length:8},(_,t)=>linear(U,row(t+1).slice(0,2))));
  assert.equal(L.size,4);
  const unmarked=[...L].filter(x=>!positive.has(x));assert.equal(unmarked.length,2);
  for(const x of unmarked){if(point.has(x)){ok=false;break;}point.set(x,6+i);}
  if(!ok)break;
 }
 if(ok)clean.push(n);else excluded++;
 n++;
}
assert.equal(n,1008);assert.equal(excluded,1006);assert.deepEqual(clean,[312,458]);
console.log(JSON.stringify({classes:n,represented:48*n,excluded,remaining:clean}));
