"use strict";
function adapt(sources){
 const out={...sources};for(const n of ['local-primitive-54.js','dense-local-primitive54.js']){
  let s=out[n],mark='if(!le(q(3,5),den))throw Error("corrected local curvature");';if(s.split(mark).length!==2)throw Error("local marker");
  s=s.replace(mark,'const correction=le(q(3,5),den)?0:m.ceilMicro(div(mul(h.b2,sub(div(1,den),q(5,3))),a));');
  if(s.split('baseMinimum:need}').length!==2)throw Error("fee marker");out[n]=s.replace('baseMinimum:need}','baseMinimum:need+correction}');}
 const n='threshold-module.js',src=out[n],start=src.indexOf(' function thresholds(goal)'),stop=src.indexOf(' return {thresholds,gain',start);if(start<0||stop<0)throw Error("threshold marker");
 const ss=src.slice(start,stop);if(ss.split('q(k,1000000)').length!==3)throw Error("threshold tests");
 const t=ss.replace('if(!le(q(3,5),kappa))throw Error("corrected gain curvature");','const fee=le(q(3,5),kappa)?q(0):div(mul(b2,sub(div(1,kappa),q(5,3))),low);').replaceAll('q(k,1000000)','sub(q(k,1000000),fee)');out[n]=src.slice(0,start)+t+src.slice(stop);return out;
}
module.exports={adapt};