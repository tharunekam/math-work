"use strict";
const {intersectKnownHull}=require("./torus-characteristic-model.js");
function registerConvolutionProfile(data,z,hull){
 const key=z.support.join(","),D=z.support.reduce((x,y)=>x*y,1),entries=data.known[key]??[];
 if(z.D!==D||z.phases.length!==6||!(key in data.R))throw Error("invalid support");
 if(entries.some(row=>String(row.prime)===String(z.prime)))throw Error("prime already registered in "+key);
 const exact=z.phases.map((t,j)=>{if(t.phase!==j)throw Error("phase order");
  return Array.from({length:2**z.support.length-1},(_,k)=>{const mask=k+1,d=z.support.reduce((v,q,i)=>mask&(1<<i)?v*q:v,1);
   const sh=intersectKnownHull(t.frontier,d,(z.mode===3?1:2)*d,hull);
   return [mask,sh];});});
 data.known[key]=[...entries,{support:z.support,mode:z.mode,prime:z.prime,exact}];
 if(data.known[key].filter(x=>x.mode===z.mode).length>data.R[key][z.mode===3?1:0])throw Error("oversubscribed R");
}
module.exports={registerConvolutionProfile};
