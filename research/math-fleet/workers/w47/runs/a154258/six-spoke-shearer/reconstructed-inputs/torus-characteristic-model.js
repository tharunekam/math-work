"use strict";
const {makeBoxCaps}=require("./torus-characteristic-bounds.js");
function intersectKnownHull(shape,side,joint,hull){
 if(shape.every(([x,y])=>x<=side&&y<=side&&x+y<=joint))return shape;
 const limit=Math.min(side,joint,shape[shape.length-1][0]),pts=[];let i=0;
 for(let x=0;x<=limit;x++){while(i+1<shape.length&&shape[i+1][0]<x)i++;
  let y=shape[i][1];if(x>shape[i][0]){const [a,b]=shape[i],[c,e]=shape[i+1],num=(c-x)*b+(x-a)*e;
   if(!Number.isSafeInteger(num))throw Error("frontier interpolation exactness");y=Math.floor(num/(c-a));}
  pts.push([x,Math.min(y,side,joint-x)]);}
 return hull(pts);
}
function characteristicGeometry(groups){
 const map=Object.fromEntries(groups.map(g=>[g.support.join(","),g])),cap=makeBoxCaps(),memo=new Map();
 function known(z,U,d,j,shape,hull){const D=U.reduce((x,y)=>x*y,1),v=cap(D,d,z.mode,j,z.prime,true);
  return intersectKnownHull(shape,v.side,v.joint,hull);}
 function residual(U,d,counts,used,j,special){
  const D=U.reduce((x,y)=>x*y,1),group=map[U.join(",")];if(!group)throw Error("unknown support");
  const id=[D,d,...counts,j%3!==0,special,...used.map(z=>z.prime)].join(",");
  if(memo.has(id))return memo.get(id);
  let side=0,joint=0;
  for(const [k,m] of group.modes.entries()){const r=counts[k];if(r===0)continue;
   const smax=m.mode===3?special:d,tmax=m.mode===3?special:2*d;
   const clip=z=>({side:Math.min(smax,z.side),joint:Math.min(tmax,2*smax,z.joint)});
   const bulk=clip(cap(D,d,m.mode,j,m.lower,false));
   const seen=new Set(used.filter(z=>z.mode===m.mode).map(z=>String(z.prime)));
   const exc=m.hits.filter(p=>!seen.has(String(p))).map(p=>clip(cap(D,d,m.mode,j,p,true)));
   function upper(key){const extras=exc.map(z=>Math.max(0,z[key]-bulk[key])).sort((a,b)=>b-a).slice(0,r);
    return r*bulk[key]+extras.reduce((x,y)=>x+y,0);}
   const s=upper("side");side+=s;joint+=Math.min(upper("joint"),2*s);
  }
  const v={side,joint};memo.set(id,v);return v;}
 return {known,residual};
}
module.exports={characteristicGeometry,intersectKnownHull};
