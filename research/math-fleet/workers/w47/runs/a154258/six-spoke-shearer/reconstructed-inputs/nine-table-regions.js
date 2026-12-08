"use strict";
const {makeBoxCaps}=require("./torus-characteristic-bounds.js");
const {unseen}=require("./nine-support-geometry.js");
function tableRegions(old,blocks,tables){
 const regions={...old},cap=makeBoxCaps(),evidence=[];
 for(const shape of blocks){
  if(!tables.some(x=>String(x.S)===String(shape.s)))continue;
  const D=shape.s.reduce((a,b)=>a*b,1),phi=shape.s.reduce((a,b)=>a*(b-1),1);
  for(const parity of [0,1]){
   let side=0n,joint=0n;
   for(const m of shape.modes){
    const rec=tables.find(x=>String(x.S)===String(shape.s)&&x.mode===m.mode);
    const tail=rec?rec.ordered_prime_cap:unseen(D,phi,m.mode,m.multiplier,m.hits);
    const lower=rec?2n*BigInt(rec.index)*BigInt(rec.first_multiplier)+1n:BigInt(m.lower);
    const hits=rec?rec.certified_explicit:m.hits;
    const ceiling=cap(D,D,m.mode,parity,lower,false);
    side+=BigInt(tail)*BigInt(ceiling.side);joint+=BigInt(tail)*BigInt(ceiling.joint);
    for(const p of hits){const prime=BigInt(p);const b=cap(D,D,m.mode,parity,prime,true);
      side+=BigInt(b.side);joint+=BigInt(b.joint);}
   }
   const key=parity+"/"+shape.s.join(","),was=old[key].map(v=>v.map(BigInt));
   const oldSide=was.flat().reduce((a,b)=>a>b?a:b),oldJoint=was.reduce((a,v)=>a>v[0]+v[1]?a:v[0]+v[1],0n);
   if(side>oldSide)side=oldSide;if(joint>oldJoint)joint=oldJoint;
   if(joint>2n*side)joint=2n*side;if(side>joint)side=joint;
   const lo=joint-side;
   regions[key]=(lo===side?[[lo,side]]:[[lo,side],[side,lo]]).map(v=>v.map(String));
   evidence.push({S:shape.s,parity,old_side:String(oldSide),old_joint:String(oldJoint),side:String(side),joint:String(joint)});
  }
 }return {regions,evidence};
}
module.exports={tableRegions};
