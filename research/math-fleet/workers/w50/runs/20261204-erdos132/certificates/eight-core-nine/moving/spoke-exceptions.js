'use strict';
const {sub,add,mul,square,scale,radical,quotient,gcd,key}=require('./polynomial.js');
// Add parameter values where three nominally fresh spokes can become old or merge.
function spokeExceptions(model,data){
 const cuts=new Map(data.supports.map(x=>[x.join(','),x])),bad=data.forbidden.map(BigInt);
 for(const {point,spokeLabels} of data.generic){
  const [x,y,dx,dy,h,H]=point.map(f=>f.map(BigInt));if(!H.length)continue;
  const d=square(h),labels=model.old.map(L=>[mul(L,d),[]]),novel=new Map();
  for(let i=0;i<model.pins.length;i++){
   const a=spokeLabels[i];if(a<model.old.length||novel.has(a))continue;
   const [u,v]=model.pins[i],p=sub(x,mul(u,h)),q=sub(y,mul(v,h));
   novel.set(a,[add(add(square(p),square(q)),mul(H,add(square(dx),square(dy)))),scale(add(mul(p,dx),mul(q,dy)),2)]);
  }
  for(const [u,v] of novel.values()){
   for(const [w,z] of labels){const U=sub(u,w),V=sub(v,z);const norm=sub(square(U),mul(H,square(V)));
    if(!norm.length)throw Error('identical labels in distinct spoke bins');
    const f=radical(norm),c=quotient(f,gcd(f,bad));if(c.length>1)cuts.set(key(c),c.map(String));
   }labels.push([u,v]);
  }
 }return [...cuts.values()];
}
module.exports={spokeExceptions};
