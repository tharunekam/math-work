"use strict";
const {patch,fillSkyline,materialize}=require("./stepped_patch.cjs");
function targetPatches(scales,sideTriples) {
  const oddSides=[...new Set(sideTriples.filter(t=>t[0]>98).flat().filter(s=>s%4===2).map(s=>s/2))];
  const set=new Set(scales),out=[];
  for(const a of scales)for(const b of scales){
    const c=a+b;if(a>=b||!set.has(c))continue;
    for(let h=0;h<8;h++){
      const e=[0,1,2].map(i=>h>>i&1?1:-1);
      for(const D of oddSides){
        const q={D,a,b,c,e},p=patch(q);if(!p)continue;
        const area=p.sky.reduce((v,k)=>v+D-k,0);
        if(area>0&&area%2===0)out.push({...q,n:area/2,sky:p.sky,pieces:p.pieces});
      }
    }
  }
  return out;
}
// Group a single largest-scale slice by area. Store each subset as an exact
// integer of at most 35 bits, so orders six and seven need no global mask list.
function searchLargest(all,cases,order,largeIndex) {
  const largest=all[largeIndex],map=new Map();
  function choose(start,left,total,mask){
    if(!left){if(!map.has(total))map.set(total,[]);map.get(total).push(mask);return;}
    for(let i=start;i<=largeIndex-left;i++)choose(i+1,left-1,total+all[i]**2,mask+2**i);
  }
  if(largeIndex<order-1)return {largest,tried:0,fit_rejected:0,nodes:0,boards:[]};
  choose(0,order-1,largest**2,2**largeIndex);
  let tried=0,fitRejected=0,nodes=0;const boards=[],seen=new Set();
  for(const q of cases){
    const possible=map.get(q.n);
    if(!possible||2*largest>q.D||q.a===largest||q.b===largest||q.c===largest)continue;
    const bits=[q.a,q.b,q.c].map(k=>2**all.indexOf(k));
    const blocked=mask=>bits.some(bit=>Math.floor(mask/bit)%2);
    const fits=(w,h)=>w<=q.D&&q.sky[q.D-w]+h<=q.D;
    if(!fits(largest,2*largest)&&!fits(2*largest,largest)){
      for(const v of possible)if(!blocked(v))fitRejected++;
      continue;
    }
    for(const v of possible){
      if(blocked(v))continue;
      const xs=[];for(let bits=v,j=0;bits;j++,bits=Math.floor(bits/2))if(bits%2)xs.push(all[j]);
      const r=fillSkyline(q.D,q.sky,xs);nodes+=r.nodes;tried++;
      if(!r.tiles)continue;
      const tiles=materialize(q.D,q.pieces,r.tiles),mask=tiles.reduce((m,[k])=>m|1n<<BigInt(k-1),0n).toString(16);
      if(!seen.has(mask)){seen.add(mask);boards.push({side:2*q.D,mask,patch:[q.a,q.b,q.c,q.e],extra:xs,tiles});}
    }
  }
  return {largest,tried,fit_rejected:fitRejected,nodes,boards};
}
module.exports={targetPatches,searchLargest};