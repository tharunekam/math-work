'use strict';
const {q,sub,anchors,palette,trim,scale,gcdInt}=require('./polynomial.js');
const {candidates,grade}=require('../../ten-core-nine/fields/modular-observers.js');
const {verifyFibers}=require('../../ten-core-nine/fields/fiber-identities.js');
function rational(a,b){
 let g=gcdInt(a,b)*(b<0n?-1n:1n);
 return b/g===1n?String(a/g):String(a/g)+'/'+String(b/g);
}
function fieldRecord(coeffs){
 const f=coeffs.map(BigInt),d=f.length-1;
 function reduce(poly){
  let den=1n,v=poly;
  while(v.length>d){
   const k=v.length-f.length,t=v.at(-1),b=f.at(-1);
   v=sub(scale(v,b),[...Array(k).fill(0n),...scale(f,t)]);den*=b;
  }
  return Array.from({length:d},(_,i)=>rational(v[i]||0n,den));
 }
 return {f:f.map(x=>rational(x,f.at(-1))),lengths:palette().map(reduce)};
}
function pattern(){
 const base=anchors(),old=palette(),labels=[];
 for(let i=0;i<base.length;i++)for(let j=i+1;j<base.length;j++){
  const d=q(sub(base[i][0],base[j][0]),sub(base[i][1],base[j][1]));
  const index=old.findIndex(x=>x.join(',')===d.join(','));if(index<0)throw Error('pin word');labels.push(index);
 }return labels;
}
function gradeFactor(f){
 const p=pattern(),r=fieldRecord(f);let prime=100003;
 for(let trial=0;trial<12;trial++){const c=candidates(p,r,prime);
  try{
   const injectivity=verifyFibers(p,r,c),hist=grade(c);
   return {factor:f,prime:c.p,root:c.z,sites:c.nonpins.length,injectivity,hist};
  }catch(e){if(!/collapsed|collide|mismatch|singular modular divisor/.test(String(e)))throw e;prime=c.p+1;}
 }throw Error('no injective reduction for '+f);
}
module.exports={gradeFactor,fieldRecord,pattern};
if(require.main===module){
 const f=require('./exceptional-factors.json').factors;
 const lo=Number(process.argv[2]||0),hi=Number(process.argv[3]||f.length);
 console.log(JSON.stringify(f.slice(lo,hi).map(gradeFactor)));
}
