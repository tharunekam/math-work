'use strict';
const P=require('./polynomial.js');
const {observerProjection,model556}=require('./observer-projection.js');
const {model597,model1562}=require('./square-models.js');
const {genericGrade,factor7}=require('./generic-extensions.js');
const {verifyFibers}=require('../../ten-core-nine/fields/fiber-identities.js');
const {candidates,grade}=require('../../ten-core-nine/fields/modular-observers.js');
function getModel(id,pattern){
 if(id===597)return model597(pattern);if(id===1562)return model1562(pattern);
 if(id!==556)return require('./conic-charts.js').chart(id,pattern);
 const m=model556();m.images=(x,y,h)=>[false,true].flatMap(s=>[1,-1].flatMap(a=>[1,-1].map(b=>[P.scale(s?y:x,a),P.scale(s?x:y,b),h])));return m;
}
function parameters(model,id){const projection=observerProjection(model);
 const family=id===1562?{genericCount:projection.generic.length,exceptional:require('./spoke-exceptions.js').spokeExceptions(model,projection)}:genericGrade(model,projection);
 const map=new Map();for(const support of family.exceptional)for(const f of factor7(support.map(BigInt)))map.set(f.join(','),f.map(String));
 return {family,factors:[...map.values()]};
}
function rational(a,b){const g=P.gcdInt(a,b)*(b<0n?-1n:1n);return b/g===1n?String(a/g):String(a/g)+'/'+String(b/g);}
function fieldRecord(model,factor){
 const f=factor.map(BigInt),d=f.length-1;
 function reduce(v){let den=1n;while(v.length>d){
  const k=v.length-f.length,t=v.at(-1),b=f.at(-1);v=P.sub(P.scale(v,b),[...Array(k).fill(0n),...P.scale(f,t)]);den*=b;
 }return Array.from({length:d},(_,i)=>rational(v[i]||0n,den));}
 return {f:f.map(x=>rational(x,f.at(-1))),lengths:model.old.map(reduce)};
}
function pinWord(model){const {form:[A,B,C],pins,old}=model,word=[];
 for(let i=0;i<pins.length;i++)for(let j=i+1;j<pins.length;j++){
  const x=P.sub(pins[i][0],pins[j][0]),y=P.sub(pins[i][1],pins[j][1]);
  const d=P.add(P.add(P.scale(P.square(x),A),P.scale(P.mul(x,y),B)),P.scale(P.square(y),C)),
   k=old.findIndex(v=>v.join(',')===d.join(','));if(k<0)throw Error('pin word');word.push(k);
 }return word;
}
function gradeFactor(model,factor){const word=pinWord(model),r=fieldRecord(model,factor);let prime=100003;
 for(let j=0;j<12;j++){const c=candidates(word,r,prime);
  try{const injectivity=verifyFibers(word,r,c);return {factor,prime:c.p,root:c.z,sites:c.nonpins.length,injectivity,hist:grade(c)};}
  catch(e){if(!/collapsed|collide|mismatch|singular modular divisor/.test(String(e)))throw e;prime=c.p+1;}
 }throw Error('no faithful reduction for '+factor);
}
module.exports={getModel,parameters,gradeFactor,fieldRecord,pinWord};
if(require.main===module){const id=Number(process.argv[2]),patterns=require(process.argv[3]).patterns,m=getModel(id,patterns[id]);
 const {factors,family}=parameters(m,id);console.log(JSON.stringify({family,factors,grades:factors.map(f=>gradeFactor(m,f))}));}
