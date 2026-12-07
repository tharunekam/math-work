"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),path=require("node:path"),{build}=require("./conditional-assignment");
const n=51,limit=Number(process.argv[2]||96),den=100000000n;
const shifts=[-1024,-512,-256,-128,-64,-32,-16,-8,-4,-2,-1,0,1,2,4,8,16,32,64,128,256,512,1024];
const {a,w2,w3}=require("./research-notes/asymptotic/energy-costs-capacity").pricesForVariance(n,limit);
const graph=null,powers=[1,3,5,7,9,11,13],families={};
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
const H=["natural-schatten-tangents","natural-adjoint-schatten"].map(f=>tables(f));
const datasets=[H[0].allLags,H[1].allLags];const cur=JSON.parse(fs.readFileSync("schatten-lags51.json")),mixed=JSON.parse(fs.readFileSync("cumulative-lags51.json"));
console.log([n,limit,shifts.length,2*powers.length+7].join(" "));console.log(shifts.join(" "));console.log(w2.join(" "));console.log(w3.join(" "));
for(let typ=0;typ<3;typ++)for(let k=0;k<powers.length;k++){
 const HH=Array.from({length:n},(_,d)=>[0,1].map(h=>{
  if(!d)return 0n;if(typ<2)return BigInt(datasets[typ][powers[k]][d][h]);
  let r=2n*a[d]*BigInt(H[1].unit)/1000000n;for(let j=0;j<=k;j++)r+=BigInt(datasets[1][powers[j]][d][h]);return r;
 }));
 console.log(HH.map(a=>a.join(" ")).join(" "));
 const f=typ<2?cur.families[["natural-schatten-tangents","natural-adjoint-schatten"][typ]]:mixed.families.cumulative;
 for(const row of f[powers[k]])console.log(row.map(x=>x===null?"-":x).join(" "));
}
