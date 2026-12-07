import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { rankOneSegment } from "./rank_one_plane_cutoff.mjs";

import { pathToFileURL } from "node:url";

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const cert=JSON.parse(readFileSync(new URL("two-rank-plane-hybrid.json",import.meta.url),"utf8"));
  const raw=rankOneSegment(cert.cutoff,cert.projection,cert.weight_scale_bits,[],cert.tail_assigned_to_second_from);
  assert.equal(raw.count,cert.primes);
  const result=conditionalTwin(raw,cert.projection.length);
  assert.deepEqual(result,cert.result);
  assert(result.guarantee>0);
  console.log("All",result.size,"first projective classes leave both conditional scalar deficits positive.");
  console.log("Uniform conditional deficit at least",result.guarantee+"/"+result.unit);
  console.log("Worst first class",result.worst,"winning responsibility mask",result.mask);
}

export function conditionalTwin(raw,lowCount,denominators=null){
  const {dimensions,scale}=raw, len=raw.bins.length;
  const mults=[[4,3],[3,2],[5,4],[7,6],[11,10],[13,12]].slice(0,lowCount);
  const denom=mults.reduce((s,t)=>s*t[1],1), unit=denom*scale, masks=1<<lowCount;
  const totalWithTail=raw.tailBins.reduce((a,b)=>a+b,0);
  const upperWeight=mults.reduce((s,t)=>s*t[0],1);
  if(!Number.isSafeInteger(totalWithTail*upperWeight))throw Error("sum outside exact integer range");
  const supports=Uint8Array.from({length:len},(_,i)=>{
    let mask=0;for(let j=0;j<lowCount;j++){const t=dimensions[j];if(Math.floor(i/t.stride)%t.buckets)mask|=1<<j;}return mask;
  });
  const mul=Float64Array.from({length:masks},(_,mask)=>{
    let n=denom;for(let j=0;j<lowCount;j++)if(mask>>j&1)n=n*mults[j][0]/mults[j][1];
    if(!Number.isSafeInteger(n))throw Error("rounding");return n;
  });
  function scores(mask,tail){
    let data=Float64Array.from(tail?raw.tailBins:raw.bins,(v,i)=>v*mul[supports[i]&mask]),lo=1,remain=len;
    for(const {r,Q,buckets,offsets,full}of dimensions){
      remain/=buckets;const next=new Float64Array(lo*full*remain);
      for(let c=0;c<full;c++){
        const levels=[0];for(let h=r;h<=Q;h*=r)levels.push(offsets[h]+(c<Q?c%h:h+(c-Q)%(h/r)));
        for(let j=0;j<remain;j++){const dst=lo*(c+j*full),src=lo*j*buckets;
          for(const level of levels){const k=src+lo*level;for(let i=0;i<lo;i++)next[dst+i]+=data[k+i];}}}
      lo*=full;data=next;
    }
    return data;
  }
  function transverse(data){
    let lo=1;for(const {r,Q,full}of dimensions){const hi=data.length/(lo*full),next=new Float64Array(data.length);
      for(let k=0;k<hi;k++)for(let j=0;j<lo;j++){
        let ofs=j+lo*k*full,bestVal=-1,second=-1,cl0=-1;const by=new Float64Array(r+1);
        for(let c=0;c<full;c++){let cl=c<Q?c%r:r;by[cl]=Math.max(by[cl],data[ofs+c*lo]);}
        for(let cl=0;cl<=r;cl++){if(by[cl]>bestVal){second=bestVal;bestVal=by[cl];cl0=cl;}else if(by[cl]>second)second=by[cl];}
        for(let c=0;c<full;c++)next[ofs+c*lo]=(c<Q?c%r:r)===cl0?second:bestVal;
      }lo*=full;data=next;}return data;
  }
  const size=dimensions.reduce((s,d)=>s*d.full,1),chosen=new Uint8Array(size),anti=new Float64Array(size);
  const bestA=new Float64Array(size),bestB=new Float64Array(size);
  for(let mask=0;mask<masks;mask++){
    const a=scores(mask,false),b=transverse(scores(masks-1-mask,true));
    for(let i=0;i<size;i++){let v;
      if(denominators){
        const need=(loss,d4)=>loss<=0?0:Number((BigInt(loss)*BigInt(d4)+4n*BigInt(unit)-1n)/(4n*BigInt(unit)));
        v=Math.min(need(unit-a[i],denominators[mask][0][0]),need(unit-b[i],denominators[masks-1-mask][1][0]));
      }else v=Math.max(0,unit-Math.max(a[i],b[i]));
      if(v>anti[i]){anti[i]=v;chosen[i]=mask;bestA[i]=a[i];bestB[i]=b[i];}}
  }
  let worst=0;for(let i=1;i<size;i++)if(anti[i]<anti[worst])worst=i;
  const allocationCounts=Array(masks).fill(0);
  for(const mask of chosen)allocationCounts[mask]++;
  return {lowCount,size,unit,worst,guarantee:anti[worst],mask:chosen[worst],conditional:[bestA[worst],bestB[worst]],
    allocationCounts};
}
