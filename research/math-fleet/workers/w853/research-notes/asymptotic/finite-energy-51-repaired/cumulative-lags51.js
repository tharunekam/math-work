"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),path=require("node:path"),{build}=require("./conditional-assignment");
const n=51,limit=Number(process.argv[2]||96),den=100000000n;
const shifts=[-1024,-512,-256,-128,-64,-32,-16,-8,-4,-2,-1,0,1,2,4,8,16,32,64,128,256,512,1024];
const {a,w2,w3}=require("./research-notes/asymptotic/energy-costs-capacity").pricesForVariance(n,limit);
const graph=build(n,limit,[]),powers=[1,3,5,7,9,11,13],families={};
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
function tables(family){
 const file=path.join(__dirname,"research-notes/asymptotic/"+family+".js"),s=fs.readFileSync(file,"utf8"),key="let e=0n,rho=0n;",ex="return {n,unit:Number(U),powers:out};";
 const insert=family==="natural-schatten-tangents"?"let lag=null,gram=0n;":"if(p===1 && lastPower===1)return";
 for(const k of [key,ex,insert])assert(s.split(k).length===2);
 const mod={exports:{}};new Function("module",s.replace(key,"const allLags=[];"+key).replace(insert,"allLags[p]=HH.map(v=>v&&v.map(Number));"+insert).replace(ex,"return {n,unit:Number(U),powers:out,allLags};"))(mod);
 return mod.exports.one(n,13);
}
function scores(cost){
 const cap=cost.reduce((s,row)=>s+Math.max(...row.map(Math.abs)),0);assert(Number.isSafeInteger(cap));
 let b=new Float64Array([0]);for(let i=1;i<n;i++){
  const {off,edges,count}=graph.layers[i-1],a=new Float64Array(count).fill(Infinity),c=cost[i];
  for(let id=0;id<b.length;id++){const v=b[id];for(let k=off[id];k<off[id+1];k++){const e=edges[k],j=e%n,to=(e-j)/n;a[to]=Math.min(a[to],v+c[j]);}}b=a;
 }const out=Array(limit+1).fill(null);for(let i=0;i<b.length;i++){assert(Number.isSafeInteger(b[i]));out[graph.terminal[i]]=b[i];}return out;
}
const H=tables("natural-adjoint-schatten"),P={};
for(const r of [1,2,3,4,5,6,7]){
 const HH=Array.from({length:n},(_,d)=>[0,1].map(k=>!d?0n:Array.from({length:r},(_,j)=>BigInt(H.allLags[2*j+1][d][k])).reduce((v,w)=>v+w,0n)));
 P[2*r-1]=shifts.map(s=>scores(Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
  if(!i||!j)return 0;const d=BigInt(j-i),raw=2n*(den/1000000n)*a[i]*d;
  const v=raw+floor(den*d*HH[i][d>=0n?0:1],BigInt(H.unit))-BigInt(s)*d*d*(s>=0?w3:w2)[i];
  return Number(v);
 }))));
}
console.log(JSON.stringify({n,limit,den:Number(den),shifts,families:{cumulative:P}}));
