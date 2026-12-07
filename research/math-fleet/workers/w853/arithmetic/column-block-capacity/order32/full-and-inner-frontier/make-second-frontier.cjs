"use strict";
function screen(load,stockInputs,common,dualSource,checkerSource,firstDistances) {
 const src={...stockInputs,"energy-dual-check.js":checkerSource,"energy-dual.js":dualSource};
 const old=load(src),fast=load({...src,"four-block-certificate.js":common});
 const en=old.get("./prefix-minimum-energy").minimumEnergy,oldCheck=old.get("./energy-dual-check").check;
 const solver=fast.get("./energy-dual").energyDual,prices=fast.get("./energy-dual-check").prices;
 const suggest=fast.get("./suggest-profile").suggest, weights=fast.get("./four-block-certificate").columnWeights;
 const entries=[];for(const d of firstDistances)for(let e=1;e<32;e++)if(d!==e){
  const prefix=[d,e],f=Array(32).fill(0);f[d]=1;f[e]=2;
  const emin=en(f);if(emin>=186){entries.push({prefix,type:"high",emin});continue;}
  const a=f.slice();let label=3;for(let h=1;h<32;h++)if(!a[h])a[h]=label++;
  let record=null;
  for(const profile of [a,suggest(f,75),suggest(f,35)]){
   const w=weights(profile),{base,cost}=prices(profile,w),z=solver(prefix,32,cost.map(r=>r.map(Number)),Number(base),185);
   if(z.value<=0)continue;
   const proof={prefix,profile,weights:w,dual:{mu:String(z.mu),dual_rows:z.rows.map(String),dual_columns:z.cols.map(String),value:String(z.value)}};
   const receipt=oldCheck(proof);record={prefix,type:"dual",proof,receipt};break;
  }
  entries.push(record||{prefix,type:"open",emin});
 }
 return {n:32,threshold:186,firstDistances,entries};
}
module.exports={screen};
