"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),path=require("node:path");
const n=52,source=fs.readFileSync(path.join(__dirname,"research-notes/asymptotic/weighted-orphan-cut.js"),"utf8");
const loop="for(let orphan=n%2?0:-1;orphan<(n%2?Math.floor(n/2):0);orphan++)",key="normSquaredUpper:Number";assert(source.includes(loop)&&source.includes(key));
const mod={exports:{}};new Function("module",source.replace(loop,"for(let orphan=-1;orphan<0;orphan++)").replace(key,"lags:lag.map(a=>a.map(Number)),"+key))(mod);
const proj=mod.exports.verify(n,n).rows[0],{build,minimize}=require("./conditional-assignment");
const upper=Number(process.argv[2]||94),D=build(n,upper,[]),shifts=[-64,-32,-16,-8,-4,-2,-1,0,1,2,4,8,16,32,64];
const cap=require("./research-notes/asymptotic/energy-costs-capacity").pricesForVariance(n,upper),P=Array.from({length:upper+1},()=>[]);
for(const t of shifts){
 const cost=Array.from({length:n},(_,d)=>Array.from({length:n},(_,j)=>{
  if(!d||!j)return 0;
  const x=j-d,v=BigInt(x)*BigInt(proj.lags[d][x>=0?0:1])-BigInt(t)*BigInt(x*x)*(t>=0?cap.w3:cap.w2)[d];
  assert(v<100000000000000n&&v> -100000000000000n);
  return Number(v);
 }));
 for(const row of minimize(D,cost))P[row.L].push(row.value);
}
console.log(JSON.stringify({n,upper,shifts,unit:1000000000,proj,P}));
