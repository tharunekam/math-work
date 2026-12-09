'use strict';
const {divZ,primitiveZ}=require('../six-higher-model-nine-projection.js');
const {divisors}=require('./five-height-rationals.js');
const {grade:words}=require('./seven-unequal-words.js');
const {grade:fiber}=require('./saturated-observers.js');
function factor(p){
 p=primitiveZ(p);const out=[];while(p.length>1&&!p[0]){out.push([0n,1n]);p=p.slice(1);}if(p.length<=1)return out;
 let again=true;while(p.length>=3&&again){again=false;outer:for(const a of divisors(Number(p[0])))for(const b of divisors(Number(p.at(-1))))for(const sign of [-1,1]){
  const l=primitiveZ([BigInt(a*sign),BigInt(b)]),q=divZ(p,l);if(q){out.push(l);p=q;again=true;break outer;}
 }}if(p.length>=2)out.push(p);return out;
}
function grade(h,w=null){
 if(!w)w=words(h,true);const map=new Map();
 for(const x of w.supports)for(const p of factor(x.p.map(BigInt)))map.set(p.join(),p);
 const out=[];for(const p of map.values()){
  if(p.length===2){if(p[0]>=0n)continue;const v=Number(-p[0])/Number(p[1]),P=[[-4,0],[0,0],[4,0],[h-2,1],[h,1],[h+2,1]],L=new Set(P.flatMap(([x,y],j)=>P.slice(0,j).map(([a,b])=>(x-a)**2*Number(p[1])+(y-b)**2*Number(-p[0]))));if(!v||L.size!==7||L.has(0))continue;}
  const s={id:h,p:p.map(Number),colors:7,q:[['1/4','0'],['1/2','0'],[h+'/4','0'],[h+'/8','0'],[h*h+'/16','1/16']]};
  const z=fiber(s);if(z.survive)throw Error('unequal progression survivor '+p);out.push(z);
 }return {h,words:w.words,generic:w.generic.length,supports:w.supports.length,tests:out};
}
module.exports={factor,grade};if(require.main===module)for(const h of [0,1])console.log(JSON.stringify(grade(h)));
