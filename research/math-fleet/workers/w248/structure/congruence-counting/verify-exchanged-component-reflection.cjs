'use strict';
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {nearScreen}=require('./coherent-reflected-placements.cjs');
function verify(){
 const out=[];
 for(const [q,n,indices] of [[18,34,[0,3,22]],[18,35,[0,7,20]]]){
  const shapes=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned,b=4*q-1-2*n;
  for(const i of indices){
   const a=shapes[i],v=a.map(([w,x,y,z])=>[w,-x,-y,z]);
   const x=nearScreen([a],[v],q,q,n,n,3,4+2*b,[1],false,true),y=nearScreen([a],[v],q,q,n,n,3,4+2*b,[1]);
   if(x.disjoint!==y.disjoint||x.withBoth>y.withBoth||x.withRot>y.withRot||x.exchangeEligible>x.disjoint)throw Error('incoherent screen comparison');
   out.push({q,n,index:i,shapes:shapes.length,disjoint:y.disjoint,exchangeEligible:x.exchangeEligible||0,beforeRotation:y.withRot,afterRotation:x.withRot,beforeBoth:y.withBoth,afterBoth:x.withBoth});
  }
 }return out;
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
