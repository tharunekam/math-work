"use strict";
const {orientByChains}=require("../n51-diagonal/orient_sequence_chain.mjs");

// Generate all distinct permutations obtained by removing one index
// and inserting it at a new position, including the original order.
function neighbors(order) {
  const out=[order.slice()],seen=new Set([order.join(",")]);
  for(let i=0;i<order.length;i++)for(let j=0;j<order.length;j++){
    if(i===j)continue;
    const q=order.slice(),v=q.splice(i,1)[0];q.splice(j,0,v);
    const key=q.join(",");if(!seen.has(key)){seen.add(key);out.push(q);}
  }
  return out;
}
function twoOrderRepairs(side,labels,A,B,preferred,requested={}) {
  if(labels.reduce((s,k)=>s+k*(k+1),0)!==side*side||new Set(labels).size!==labels.length)throw Error("Bad oblong inventory");
  const us=neighbors(A),vs=neighbors(B),n=labels.length;
  const ranks=vs.map(q=>{const rank=new Int16Array(n);q.forEach((j,i)=>rank[j]=i);return rank;});
  const dx=new Int32Array(n),dy=new Int32Array(n);
  // Both possible side lengths of tile k are at least k. Violation of
  // either weighted chain bound rules out all 2^n orientations.
  function lowerFits(u,r) {
    for(let i=0;i<n;i++){
      const k=u[i],rk=r[k];let x=0,y=0;
      for(let j=0;j<i;j++){
        const h=u[j];
        if(r[h]<rk){if(dx[h]>x)x=dx[h];}
        else if(dy[h]>y)y=dy[h];
      }
      dx[k]=x+labels[k];dy[k]=y+labels[k];
      if(dx[k]>side||dy[k]>side)return false;
    }
    return true;
  }
  const stats={tested:0,lowerBoundRejects:0,fullOrientationTests:0,orientationNodes:0,
    fullOrientationRejects:0,limited:0,firstVariants:us.length,secondVariants:vs.length};
  let witness=null;
  for(let i=requested.firstBegin??0;i<Math.min(requested.firstEnd??us.length,us.length)&&!witness;i++){
    for(let j=0;j<vs.length&&!witness;j++){
      stats.tested++;
      if(!lowerFits(us[i],ranks[j])){stats.lowerBoundRejects++;continue;}
      const q=orientByChains(labels,us[i],vs[j],side,{preferred,cap:requested.perOrderCap??Infinity});
      stats.fullOrientationTests++;stats.orientationNodes+=q.stats.nodes;
      if(q.status==="WITNESS"){witness={i,j,first:us[i],second:vs[j],tiles:q.witness};}
      else if(q.status==="INFEASIBLE")stats.fullOrientationRejects++;else stats.limited++;
    }
  }
  if(witness){
    const cells=new Uint8Array(side*side);
    for(const [k,x,y,w,h] of witness.tiles){
      if(x<0||y<0||x+w>side||y+h>side||w*h!==k*(k+1)||w+h!==2*k+1)throw Error("Invalid tiling");
      for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j*side+i]++)throw Error("Overlap");
    }
    if(cells.some(x=>x!==1))throw Error("Holes");
  }
  return {stats,witness};
}
module.exports={neighbors,twoOrderRepairs};