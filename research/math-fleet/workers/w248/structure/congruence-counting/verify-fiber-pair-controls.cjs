'use strict';
const fs=require('node:fs'),path=require('node:path');
const [dir,source]=process.argv.slice(2),ref=require(path.join(source,'signed-pair-incidence-census.cjs')).signedPairLoss;
const out=[];
for(const [K,lo,hi] of [[9,19,38],[11,23,55],[13,27,80],[15,31,93],[18,79,140],[20,151,400]]){
 const z=ref(K,lo,0,2**20,hi),loss=new Map(),ds=[];let rowMatches=0,matrixComparisons=0,compatibleOffsets=0;
 for(let u=0;u<=Math.floor(2*z.rowHeight/lo);u++){
  const a=JSON.parse(fs.readFileSync(path.join(dir,'signed-fiber-pairs-k'+K+'-from-'+lo+'-to-'+hi+'-u'+u+'.json')));
  if(a.K!==K||a.primitiveRows!==z.primitiveRows||a.projectiveHalfBall!==z.projectiveHalfBall||a.rowHeight!==z.rowHeight)throw Error('integral source');
  ds.push(...a.v.map(v=>[a.u,v]));rowMatches+=a.rowMatches;matrixComparisons+=a.unprunedMatrixPairs;compatibleOffsets+=a.compatibleFiberOffsets;
  for(const [n,ls]of a.levels){if(!loss.has(n))loss.set(n,Array(K+1).fill(0));for(const [h,val]of ls)loss.get(n)[h]+=val;}
 }
 const levels=[...loss].sort((a,b)=>a[0]-b[0]).map(([n,t])=>[n,t.map((v,i)=>[i,v]).filter(r=>r[1])]);
 if(JSON.stringify(levels)!==JSON.stringify(z.levels)||JSON.stringify(ds)!==JSON.stringify(z.directions)||rowMatches!==z.rowMatches||matrixComparisons!==z.matrixComparisons)throw Error('fiber incidence mismatch');
 out.push({K,lo,hi,rowMatches,matrixComparisons,compatibleOffsets,signedPairs:levels.flatMap(t=>t[1]).reduce((s,r)=>s+r[1],0)});
}console.log(JSON.stringify(out));
