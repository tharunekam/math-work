"use strict";
const {decodePacket}=require("./batch-ghost-cases");
const weighted=[7,49,77,91,119,133];
function exactCache(records){
 const texts=[...new Set([...records.values()].map(v=>v.slice(0,133)))].sort();
 const a=Array(134).fill(0n),u=Array(134).fill(0n),byWord=new Map(),byId=new Map();
 a[0]=1n;let previous="";
 for(const w of texts){
   let i=0;while(i<w.length&&w[i]===previous[i])++i;
   for(let n=i+1;n<=133;++n){
     a[n]=w[n-1]==="+"?1n:w[n-1]==="-"?-1n:0n;
     let v=BigInt(n)*a[n];for(let j=1;j<n;++j)v-=a[j]*u[n-j];u[n]=v;
   }
   byWord.set(w,weighted.map(n=>u[n]));previous=w;
 }
 for(const [id,w] of records)byId.set(id,byWord.get(w.slice(0,133)));
 return {values:byId,distinct:texts.length};
}
function seventhTable(){
 const a=[1n],u=[0n],table=new Map(),before=new Set([1,7,11,13]);
 let visits=0;
 function dfs(n){
   ++visits;let drift=0n;for(let j=1;j<n;++j)drift-=a[j]*u[n-j];
   for(const sign of [-1n,1n]){
     a[n]=sign;u[n]=drift+BigInt(n)*sign;
     if(before.has(n)&&u[n]!==1n)continue;
     if(n<19)dfs(n+1);
     else {const key=Number(u[17]);if(!table.has(key))table.set(key,new Set());table.get(key).add(Number(u[19]));}
   }
 }
 dfs(1);return {visits,rows:[...table].sort((a,b)=>a[0]-b[0]).map(([q,z])=>[q,[...z].sort((a,b)=>a-b)])};
}
function verify(packet){
 const d=decodePacket(packet),C=exactCache(d.cword),F=exactCache(d.first),demand=new Map();
 for(const [f,c] of d.cases){
   const a=C.values.get(c),b=F.values.get(f),v=a.map((x,i)=>x-b[i]);
   if(v.some(z=>z%7n))throw Error("nonintegral necessary row-7 derivative");
   const key=v.map(x=>String(x/7n)).join(",");
   demand.set(key,1+(demand.get(key)||0));
 }
 const raw=seventhTable(),table=new Map(raw.rows.map(([q,v])=>[q,new Set(v)])),surviving=[];
 for(const [key,count] of demand){
   const v=key.split(",").map(Number);
   if(v.slice(0,4).some(x=>x!==1))throw Error("unexpected first four requirements");
   if(table.get(v[4])?.has(v[5]))surviving.push([key,count]);
 }
 return {pairs:d.cases.length,firstWords:d.first.size,outputWords:d.cword.size,
   projectedTo133:[F.distinct,C.distinct],demands:[...demand].sort(),raw,surviving};
}
module.exports={exactCache,seventhTable,verify};
