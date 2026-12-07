'use strict';
function adaptGrid(s){
 return s.replaceAll('length:26','length:1+Math.ceil(n/2)').replaceAll('Array(26)','Array(1+Math.ceil(n/2))').replaceAll('i<25','i<Math.ceil(n/2)').replaceAll('r<25','r<Math.ceil(n/2)').replaceAll('k<26','k<=Math.ceil(n/2)').replaceAll('values.bounds.slice(0,-1).reverse()','values.bounds.slice(0,Math.floor(n/2)).reverse()');
}
function adaptSites(s){
 return s.replaceAll('n!==49','n!==46').replaceAll('i<25','i<23').replaceAll('length:25','length:23').replaceAll('row.slice(0,-1).reverse()','row.slice().reverse()').replaceAll('(i===24?1n:2n)*v*v','2n*v*v');
}
function build(files,raw,base,inputs,L,table,K,anti,spectral,useSectors=true){
 const m=s=>{const M={exports:{}};new Function('module','require',s)(M,{main:null});return M.exports;};
 const core=base.model(inputs).core,curve=m(files['angular/curve.js']),tight=m(files['angular/tighten.js']),marks=m(files['angular/moremarks.js']);
 const exactESP=m(files["angular-48-grid.js"]).verify(46,46).degreeTables[0].squaredMillionths;
 const prep=marks.bind(tight.bind(curve.bind(core))),basis=K.bottomPrefixes(spectral.axes),whole=[0];
 for(const a of spectral.axes.axes.flatMap(v=>v.brackets).sort((a,b)=>a[0]-b[0]).slice(1))whole.push(whole.at(-1)+a[0]);
 const original=files['baseline-source.js'],i=original.indexOf('module.exports=injectStats(applyPhysical(module.exports,'),j=original.indexOf('\n',i),k=original.indexOf('module.exports=kyFan(module.exports,');
 if(i<0||j<i||k<j)throw Error('envelope source');
 let changed=original.slice(0,i)+'module.exports=injectStats(applyPhysical(module.exports,'+JSON.stringify({[L]:table})+'));'+original.slice(j,k)+'module.exports=kyFan(module.exports,'+JSON.stringify(whole)+');\n';
 const old='const baseAnti=sub(q(131444,100000),mul(q(12557,1000000),sqrtup(q(L))));const antiLow=max(0,mul(power(vmin,2),baseAnti),sub(baseAnti,mul(q(534,1000),sqrtup(deltaSq))));';
 if(changed.split(old).length!==2)throw Error('anti input');
 const c=spectral.scale.map(BigInt),f=1000000n,F=1000001n,Q=10n**12n,N=46n,den=N*N*Q*Q;
 const baseAnti=c.reduce((r,v,i)=>r+v*v*BigInt(Math.abs(45-2*i)),0n)*f*f*Q/(den*F*F);
 const antiLower='const baseAnti=sub(q('+baseAnti+',1000000000000),q('+anti.negative+',1000000000));const antiLow=max(0,mul(power(vmin,2),baseAnti));';
 changed=changed.replace(old,antiLower).replace('filter(w=>le(q(w.lo,1000),vmin)','filter(w=>(!w.scaleDelta||le(deltaSq,q(w.scaleDelta,1000000000)))&&(!w.cap||(Number.isSafeInteger(globalThis.rawLimit48)&&globalThis.rawLimit48<=w.cap))&&le(q(w.lo,1000),vmin)');
 if(table.some(w=>!Number.isSafeInteger(w.lo*1000)||!Number.isSafeInteger(w.hi*1000)))throw Error('site micro grid');changed=changed.replaceAll('q(w.lo,1000)','q(w.lo*1000,1000000)').replaceAll('q(w.hi,1000)','q(w.hi*1000,1000000)');
 const b=m(changed),e=prep.eng;
 function patch(s){
  const v={...s},start=b.source(s['signed-finite-angular.js']),needle='if(k%2===1){const z=';
  if(start.split(needle).length!==2)throw Error('reflection branch');
  v['signed-finite-angular.js']=start.replace(needle,'if(globalThis.keepEven49&&k%2===1){const z=');
  let h=b.medium(s['medium-primitive-54.js']);
  if(!spectral.axes.axes.find(a=>a.parity===1).brackets.every(x=>x[1]<=227785000000))throw Error('even natural spectral cap');
  h=h.replaceAll('q(235,1000)','q(227785,1000000)');
  if(useSectors){
   const tag='const traceC=globalThis.keepEven49?min(previousTrace,add(1,mul(2,negative))):previousTrace;';
   const fee='const sectorCost=require("./order48-sectors").bound(L,varianceHigh,high,varV,vmin,vmax,'+JSON.stringify(anti)+','+JSON.stringify(basis)+');';
   if(h.split(tag).length!==2)throw Error('sector Ky Fan attachment');
   h=h.replace(tag,fee+'const traceC=globalThis.keepEven49?min(previousTrace,add(1,mul(2,min(negative,sectorCost)))):previousTrace;');
   const oldCap='const evenCap=up(add(varV,block(topEven,mixEven)));';
   const newCap='const sectorPlus=add(div(varianceHigh,100000),min(add(q(65,1000),q(L,200000)),add(q(37,1000),q(L,40000)),add(div(varianceHigh,4),q(1,1000),q(L,200000))));const evenSignedF=mul(power(vmax,2),sqrtup(mul(high,div(add(varianceHigh,sectorPlus),2))));const evenCap=min(up(add(varV,block(topEven,mixEven))),up(add(max(varV,topEven),evenSignedF)));';
   if(h.split(oldCap).length!==2)throw Error('even signed block');h=h.replace(oldCap,newCap);
   v['order48-sectors.js']=files['sector-ky-fan.js'];
  }
  if(!spectral.axes.axes.find(a=>a.parity===-1).brackets.slice(0,-1).every(r=>r[1]<=100000000000)||!spectral.axes.axes.find(a=>a.parity===1).brackets.slice(0,-1).every(r=>r[1]<=50000000000))throw Error('complementary spectral caps');if(!spectral.axes.axes.find(a=>a.parity===-1).brackets.slice(0,-1).every(r=>r[1]<=74000000000))throw Error('third singular cap');h=m(files['signed-rayleigh.js']).attach(h,JSON.parse(files['trial-prices.json']));const third=m(files['two-eigenvalues.js']); v['signed-finite-angular.js']=third.tail(v['signed-finite-angular.js']);const key='const sixthOld=',test='if(!le(q(1,1000000),sub(eig.low,max(evenCap,third48))))throw Error("leading reflected odd eigenspace");',built=third.medium(h);if(built.split(key).length!==2)throw Error('leading reflection hook');v['medium-primitive-54.js']=built.replace(key,test+key);return v;
 }
 const applied={...prep,eng:{...e,assemble(n,A,d){const k=e.assemble(n,A,d);const key="centered-esp-by-degree-21-169.json",prior=k.data[key],rows=prior.rows.map(r=>r.n===46?{...r,squaredMillionths:r.squaredMillionths.map((v,i)=>Math.min(v,exactESP[i]))}:r);return {...k,data:{...k.data,[key]:{...prior,rows}},std:patch(k.std),advanced:patch(k.advanced)};}}};
 const text=files['cover-model.js'],si=text.indexOf(' function solver(s){'),sj=text.indexOf('\n const get=k=>',si);
 if(si<0||sj<si)throw Error('fine variance cells');
 const solver=new Function('curve',text.slice(si,sj)+';return solver;')(curve);
 const get=k=>k==='../../conditioned-sources.json'?raw['conditioned-sources.json']:k==='prior/solver.js'?solver(base.read(k)):base.read(k);
 return m(raw['conditioned-direct.js']).run(applied,get,L).one.M.direct(L,0,true);
}
module.exports={adaptGrid,adaptSites,build};