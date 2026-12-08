'use strict';
const H=require('./three-old-subsets.js'),B=require('./subset-census.js'),P=require('../five-chord/projection.js'),{eqTester}=require('../five-chord/grade.js'),{parse}=require('../five-chord/group-palettes.js'),{realRoots}=require('../five-chord/sturm.js');
function verify(){
 const input=H.pool(),e0=[[1n,-1n],[0n,2n]],rot=([x,y])=>[P.scale(P.add(x,y),-1),x],dir=[e0,rot(e0),rot(rot(e0))];
 const on=(p,eq)=>dir.some(([x,y])=>eq(P.sub(P.mul(p.x,y),P.mul(p.y,x))));
 if(input.generic.some(c=>!on(c,p=>!p.length)))throw Error('generic site outside swapping axes');
 let fibers=0,points=0;
 for(const f of H.angles(input)){const F=parse(f);for(const r of realRoots(F)){if(!B.inSector(F,r))continue;fibers++;
   const eq=eqTester(F,r),cs=B.census(F,r,input).points.slice(6);points+=cs.length;
   if(cs.some(c=>!on(c,eq)))throw Error('off-axis low-fresh calibrated site');
 }}
 return {generic:input.generic.length,realFibers:fibers,pointTests:points};
}
module.exports={verify};
