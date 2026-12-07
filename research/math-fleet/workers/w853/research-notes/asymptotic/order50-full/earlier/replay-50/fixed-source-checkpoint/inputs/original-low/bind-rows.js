function bind(sources,kernels,rows,quintic,higher,second){
 const out={...sources};for(const name of ['threshold-module.js','medium-primitive-54.js']){
  let medium={'medium-primitive-54.js':out[name]},mk=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports};
  // The early even-trace bound below also retains the unconditional positive-block norm.
  let h=higher.replace("const tail0='eig.low,traceC,add(z,varV))';","const tail0='eig.low,traceC,add(signedOp,varV))';");
  for(const a of [rows,quintic,h,second,kernels['joint-exp-shift.js']])medium=mk(a).adapt(medium);
  let t=medium['medium-primitive-54.js'];if(name==='threshold-module.js'){
   const a="const jo=cut(k=>ok(down(add(normalized,mul(floor,add(sub(baseAdj,errAdj),mul(low,sub(q(k,1000000),q(1,256)))))))));";
   const b="const jo=cut(k=>{const r=add(sub(baseAdj,errAdj),mul(low,sub(q(k,1000000),q(1,256))));const z=add(normalized,mul(floor,sub(r,x0)));return ok(down(add(normalized,mul(floor,r))))||(le(0,z)&&ok(down(mul(ex0,z)));});".replace('ok(down(mul(ex0,z)));','ok(down(mul(ex0,z))));');
   if(t.split(a).length!==2)throw Error('missing joint check');t=t.replace(a,b);
  }
  out[name]=t;
 }return out;
}
module.exports={bind};
