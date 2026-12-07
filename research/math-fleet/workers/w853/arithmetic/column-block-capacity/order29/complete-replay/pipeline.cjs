'use strict';
function mod(s){const m={exports:{}};Function('module','require',s)(m,()=>{});return m.exports;}
function pipeline(bundle,fastFour){
 const normal=mod(bundle.engine).init(bundle);
 const fast=mod(bundle.engine).init({...bundle,f:{...bundle.f,'four-block-certificate.js':fastFour}});
 const P=JSON.parse(bundle.f['natural-normalized-21-169.json']).rows.find(r=>r.order===29).permanent;
 function produce(pre,extra=false,max=18000){return fast.go(pre,max,extra);}
 function verifyOld(row){const {p,r,inner,ends=[]}=row;
  const verdict=inner?normal.mix.mixed(p,normal.api,normal.reference,P):normal.api.check(p);
  if(JSON.stringify(verdict)!==JSON.stringify(r))throw Error('original checker differs on '+(p.fixedPrefix||[p.first]));
  for(const e of ends){const labels=Array(29).fill(0);e.prefix.forEach((d,j)=>labels[d]=j+1);
   const q=normal.api.get('./four-block-certificate').tangent(labels,e.weights,e.groups,P);
   if(q.status!=='bound'||q.base[0]<=q.base[1]||String(q.base[0]*1000000000000n/q.base[1]-1000000000000n)!==e.excessTrillionths)throw Error('original full-word check differs');}
  return verdict;
 }
 return {produce,verifyOld,parcel:normal.parcel,normal,fast};
}
module.exports={pipeline};
