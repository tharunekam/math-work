"use strict";
const {computeTail}=require("./signed-finite-angular");
const table=require("./centered-esp-by-degree-21-169.json");
function q(a,b=1){return [BigInt(a),BigInt(b)];}
function hom(input,n){
 const out=Array(n+1).fill(0n);out[0]=1n;
 for(const a of input)for(let i=1;i<=n;i++)out[i]+=BigInt(a)*out[i-1];
 return out;
}
let count=0,microMargin=null;
for(const n of [21,38,55,57])for(const bins of [[51,30,21,8,-10],[50,34,19,7,-6,-4],[54,21,18,9,5,-7],[52,26,13,9]]){
 if(bins.reduce((s,x)=>s+x,0)!==100)throw Error("signed trace");
 const abs=bins.map(Math.abs),a=hom(abs,n),signed=hom(bins,n),degree=table.rows.find(r=>r.n===n).squaredMillionths;
 const T=abs.reduce((s,x)=>s+x,0),F=abs.reduce((s,x)=>s+x*x,0),L=bins[0],rest=Math.max(...abs.slice(1)),neg=Math.max(0,...bins.map(x=>-x));
 for(const r of [6,10,12,14]){
  let total=0n,pow=100n**BigInt(n);const denominator=pow*1000000n;
  for(let k=0;k<=n;k++){
   if(k>r){const adverse=k%2?a[k]-BigInt(L)**BigInt(k):(a[k]-signed[k])/2n;total+=BigInt(degree[k])*adverse*pow;}
   if(k<n)pow/=100n;
  }
  const up=computeTail(n,r,q(L,100),q(rest,100),q(F,10000),q(L,100),q(T,100),q(neg,100));
  if(up[0]*denominator<total*up[1])throw Error(JSON.stringify([n,bins,r]));
  const margin=(up[0]*denominator-total*up[1])*1000000000n/(denominator*up[1]);
  if(microMargin===null||margin<microMargin)microMargin=margin;count++;
 }
}
console.log(JSON.stringify({spectra:4,orders:[21,38,55,57],tailCuts:[6,10,12,14],exactSignedComparisons:count,minimumOutwardSlackBillionths:String(microMargin)}));
