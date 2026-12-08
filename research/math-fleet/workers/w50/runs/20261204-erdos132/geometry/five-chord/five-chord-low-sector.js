"use strict";
const {circleField,rationalCircleField,offaxisCircleFamily,axialCircleFamily,rootAtoms}=require("../verify_eight_seven_chords.js");
function low(index,h,layers,freeAxis,freePhase){
  const off=offaxisCircleFamily(h,layers,[],rationalCircleField(h),6,null,1);
  if(off.polynomials.length)throw Error("nonaxial low seed");
  const coeff=circleField(2*h),fast=h===1?rationalCircleField(2):coeff,rows=[];
  for(let axis=0;axis<=2*(layers-1);axis++)for(let phase=0;phase<h;phase++){
    if(axis===freeAxis&&phase===freePhase)continue;
    const v=axialCircleFamily(h,layers,[],axis,phase,fast,6,true,1);
    if(v)for(const rec of v.records){if(!rec.p)throw Error("generic low seed");rows.push({...rec,axis,phase});}
  }
  const parse=s=>s.split(";").map(x=>x.split(",").map(BigInt));
  const atoms=rootAtoms(coeff,rows.map(q=>q.p)).map(P=>({polynomial:coeff.pack(P),records:rows.filter(q=>coeff.gcd(P,parse(q.p)).length===P.length).map(({axis,phase,n,d})=>({axis,phase,n,d}))}));
  const maximum=Math.max(0,...atoms.map(x=>x.records.length));if(maximum>6)throw Error("outside distinguished line");
  return {index,h,layers,freeAxis,freePhase,nonaxialAssignments:off.total,offAxisSolutions:0,axialRecords:rows.length,atoms,maximum,totalWithFourCollinear:6+4+maximum};
}
console.log(JSON.stringify([low(0,1,6,5,0),low(4,2,3,2,1)],null,2));
