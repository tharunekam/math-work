"use strict";
function repair(src){
 const out={...src};let changed=[];
 for(const [name,s] of Object.entries(src)){
  if(!s.includes('function dumb(a,b,v)'))continue;
  const o='mul(q(1,4),dumb(a,b,v),invN)',p=/const x=opx,z=mul\(min\(rawF,(mul\(sqrtup\(q\(\d+,1000\)\),rho\))\),power\(vmax,2\)\),signedOp=/g;
  if(s.split(o).length!==2||[...s.matchAll(p)].length!==1)throw Error('unexpected connected or positive block '+name);
  let v=s.replace(o,'mul(dumb(a,b,v),invN)').replace(p,'const x=opx,z=mul($1,power(vmax,2)),signedOp=');
  // For a signed, centered perturbation, its negative eigenvalue is bounded by the signed norm plus varV.
  if(v.includes('traceC,add(z,varV)'))v=v.replace('traceC,add(z,varV)','traceC,add(signedOp,varV)');
  out[name]=v;changed.push(name);
 }
 if(!changed.length)throw Error('no applicable connected-diagram kernel');
 return {sources:out,changed};
}
module.exports={repair};
