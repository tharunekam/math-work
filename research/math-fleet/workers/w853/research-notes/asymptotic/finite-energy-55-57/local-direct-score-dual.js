"use strict";
const {maximize}=require("./exact-energy-path");
function fixedComparison(n,L,local,grid=[-128,-64,-32,-16,-8,-4,0,4,8,12,16,24,32,48,64,96,128,192]){
 const raw=require("./energy-costs-capacity").pricesForVariance(n,L),joint=require("./energy-costs-joint").pricesForVariance(n,L);
 const axes=[0,1,2,4,8,16,32,64,128];
 const all=[],kinds=["capacity","joint","empty"];
 for(const kind of kinds)for(const s of axes)for(const t of grid){if(kind==="empty"&&!s)continue;
  all.push({kind,s,t});}
 const out={};for(const kind of kinds)out[kind]=[];
 // Small batches cap the live dense state arrays, even when the certified energy graph grows.
 for(let i=0;i<all.length;i+=80){
  const p=all.slice(i,i+80),v=maximize(n,L,p.map(({kind,s,t})=>(d,k)=>{
   const step=BigInt(k-d),a=kind==="capacity"?raw.a[d]:kind==="joint"?joint.a[d]:0n;
   return -16n*a*step-2n*BigInt(s)*local.f[d]*step+BigInt(t)*(t>=0?raw.w3[d]:raw.w2[d])*step*step;
  })).best;
  for(let j=0;j<p.length;j++){const {kind,s,t}=p[j];out[kind].push([s,t,v[j]]);}
 }
 const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
 function bound(lo,hi,localMax,kind){
  let best=null,at=null;
  for(const [s,t,m] of out[kind]){
   const x=BigInt(t)*BigInt(t>=0?lo:hi)-BigInt(s)*BigInt(localMax),num=x*BigInt(L)-m;
   if(best===null||num>best){best=num;at=[s,t,String(m)];}
  }
  return {lower:Number(floor(best,8n*BigInt(L))),positive:best>0n,witness:at};
 }
 return {bound};
}
module.exports={fixedComparison};
