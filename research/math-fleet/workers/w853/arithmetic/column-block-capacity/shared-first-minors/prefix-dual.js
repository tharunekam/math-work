"use strict";
const {prices}=require("../energy-dual-check");
const {assign}=require("./energy-dual");
function extend(profile,weights,prefix,dual,mode){
 const n=profile.length,model=prices(profile,weights),B=Number(model.base),mu=Number(dual.mu);
 const C=model.cost.map((row,d)=>row.map((v,k)=>Number(v)+mu*(d-k)**2));
 const all=Array.from({length:n-1},(_,i)=>i+1),free=all.filter(d=>!prefix.includes(d)),k=prefix.length;
 let A=Array(n).fill(0),V=Array(n).fill(0);
 if(mode==="global"){
   const h=assign(all.map(d=>all.map(v=>C[d][v])));
   A=[0,...h.rows];V=[0,...h.cols];
 }else{
   free.forEach((d,i)=>A[d]=Number(dual.dual_rows[i]));for(let i=0;i<free.length;i++)V[k+i+1]=Number(dual.dual_columns[i]);
   if(mode==="rows"){
     for(const d of prefix)A[d]=Math.min(...all.filter(v=>v>k).map(v=>C[d][v]-V[v]));
     for(let v=1;v<=k;v++)V[v]=Math.min(...all.map(d=>C[d][v]-A[d]));
   }else if(mode==="columns"){
     for(let v=1;v<=k;v++)V[v]=Math.min(...free.map(d=>C[d][v]-A[d]));
     for(const d of prefix)A[d]=Math.min(...all.map(v=>C[d][v]-V[v]));
   }else throw Error("extension mode");
 }
 return {mu:String(mu),base:B,rows:A.slice(1),columns:V.slice(1)};
}
function pricePlane(profile,weights,potentials,threshold){
 const {base,cost}=prices(profile,weights),n=profile.length,mu=BigInt(potentials.mu);
 if(mu<0n||potentials.rows.length!==n-1||potentials.columns.length!==n-1)throw Error("bad potentials");
 const U=potentials.rows.map(BigInt),V=potentials.columns.map(BigInt);
 const baseline=base+U.reduce((s,x)=>s+x,0n)+V.reduce((s,x)=>s+x,0n)-mu*BigInt(threshold-1);
 const slack=Array.from({length:n},()=>Array(n).fill(0n));
 for(let d=1;d<n;d++)for(let k=1;k<n;k++){
   const t=cost[d][k]+mu*BigInt((d-k)**2)-U[d-1]-V[k-1];
   if(t<0n)throw Error("infeasible global edge");
   slack[d][k]=t;
 }
 return prefix=>prefix.reduce((s,d,i)=>s+slack[d][i+1],baseline);
}
module.exports={extend,pricePlane};
