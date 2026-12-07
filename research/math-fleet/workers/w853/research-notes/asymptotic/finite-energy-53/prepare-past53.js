"use strict";
const fs=require('node:fs');
const src=fs.readFileSync('primitive-assignment.js','utf8'),tag="let best=new Float64Array(k),peak=0,tops=0;";
function changed(s,x,y){if(s.split(x).length!==2)throw Error("source marker "+x);return s.replace(x,y);}
for(const [base,out] of [['primitive-assignment','past-assignment'],['primitive-assignment65','past-assignment65']]){
 let x=fs.readFileSync(base+'.js','utf8');x=changed(x,tag,'const pg=require("./past-gram").context(n,L,g);'+tag);x=changed(x,'let x=cache.get(mask)','let x=cache.get(next[id])');x=changed(x,'L*g.off[i]*p;','L*g.off[i]*p-pg.correct(i,next[id],p);');x=changed(x,'cache.set(mask,x)','cache.set(next[id],x)');fs.writeFileSync(out+'.js',x);
}
let a=fs.readFileSync('medium-primitive-54.js','utf8');
const target=' return {gain,independent,headSlope';
const addition=` function thresholds(goal){
  if(!le(q(3,5),kappa))throw Error("corrected gain curvature");
  const ok=v=>v[0]*1000000000000n>goal*v[1];
  function cut(check){let a=0,b=8000000;if(!check(b))throw Error("no sufficient gain");while(b-a>1){const j=Math.floor((a+b)/2);if(check(j))b=j;else a=j;}return b;}
  const cap=cut(k=>ok(down(mul(normalized,explow(mul(low,sub(q(k,1000000),q(1,256))),5)))));
  const jo=cut(k=>ok(down(add(normalized,mul(floor,add(sub(baseAdj,errAdj),mul(low,sub(q(k,1000000),q(1,256)))))))));
  return [cap,jo];
 }
 return {thresholds,gain,independent,headSlope`;fs.writeFileSync('threshold-module.js',changed(a,target,addition));
for(const name of ['local-primitive-54','dense-local-primitive54']){
 let old=fs.readFileSync(name+'.js','utf8');let now=changed(old,'const need=m.ceilMicro','if(!le(q(3,5),den))throw Error("corrected local curvature");const need=m.ceilMicro');fs.writeFileSync(name+'.js',now);
}

