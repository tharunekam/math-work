'use strict';
const {convexLengthCones}=require('./convex-length-cones.cjs');
const {impossible}=require('./positive-rank-cone.cjs');
function aggregateLengthCones(n,rankCount,gapStep=0,separated=false){
 if(!Number.isInteger(n)||n<4)throw Error('at least four distinct convex pins required');
 if(separated&&(n!==12||rankCount!==9))throw Error('the separated minimum row requires the twelve-pin nine-distance scope');
 const base=convexLengthCones(n,rankCount,false),boundary=[];
 let serial=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  if(b===a+1||(a===0&&b===n-1))boundary.push(serial);
  serial++;
 }
 return domains=>{
  const low=domains.map(m=>32-Math.clz32(m&-m));
  const ordinary=base.constraints(base.ordinary,domains).filter(r=>r.strict).map(r=>r.a);
  const perimeter=Array(rankCount).fill(22);
  for(const edge of boundary)for(let k=0;k<low[edge];k++)perimeter[k]-=7;
  ordinary.push(perimeter);
  if(separated){
   const minimum=Array(rankCount).fill(0),last=domains.includes(1)?0:1;
   for(let k=0;k<=last;k++)minimum[k]=97;
   minimum[rankCount-1]=-112;ordinary.push(minimum);
  }
  if(impossible(ordinary,rankCount))return {ok:false,rule:'aggregate-convex-length'};
  const squared=base.constraints(base.squared,domains).filter(r=>r.strict).map(r=>r.a);
  const jung=Array(rankCount).fill(n*n);
  for(const rank of low)for(let k=0;k<rank;k++)jung[k]-=3;
  squared.push(jung);
  // The caller supplies a certified strict bound gapStep*(D^2-L^2)<L^2.
  if(gapStep){
   const ratio=Array(rankCount).fill(1);ratio[rankCount-1]=-gapStep;squared.push(ratio);
  }
  if(impossible(squared,rankCount))return {ok:false,rule:'aggregate-squared-gap'};
  return {ok:true};
 };
}
module.exports={aggregateLengthCones};
