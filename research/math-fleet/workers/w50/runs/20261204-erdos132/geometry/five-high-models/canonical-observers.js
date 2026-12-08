'use strict';
const {bank}=require('./step-fibers.js'),{onlyNondegenerate,commonProjection}=require('../six-higher-model-three-step-projection.js');
function partition(model){
 const K=bank(model),build=K.build;
 K.build=word=>{const z=build(word),[a,b,sg=1]=K.shape.base[word.miss[0]],Q=K.K;
  const target=Q.sub(z.B,Q.mul(Q.m(0,0,BigInt(sg)),Q.add(Q.mon(z.Y,-a,-b),Q.mon(z.Z,a,b))));
  z.newSpoke=target;z.forbidden=[z.M];
  if(word.miss.length===2||word.miss[0]!==3){
   z.forbidden.push(...Q.D.map(d=>Q.sub(target,Q.mul(z.M,d))));
   if(word.miss.length===1)z.options=[z.options[0].slice(7)];
  }return z;
 };return K;
}
function reducedRecord(bundle,id){
 const {K,build,records,forbidden,orders}=bundle,z=build(records[id].word),excluded=[...forbidden,K.rect(z.central),K.rect(z.off),...z.forbidden.map(K.rect)];
 const seed=onlyNondegenerate(K.rect(z.r),excluded),opts=z.options.map(g=>g.map(K.rect));
 return {seed,opts,orders};
}
function project(bundle,id){
 const {seed,opts,orders}=reducedRecord(bundle,id);if(!seed.length)return [];
 return commonProjection(seed,opts,orders,true);
}
module.exports={partition,reducedRecord,project};