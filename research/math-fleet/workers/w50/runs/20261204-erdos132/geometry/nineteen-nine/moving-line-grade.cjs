'use strict';
const {pp}=require('../../certificates/nine-core-nine/fields/moving-124-polynomials.js');
const {chooseField}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {affineChart,project}=require('./moving-line-projection.cjs');
const {linePatterns}=require('./seven-line-patterns.cjs');
function gradeFactor(row,cap,fac){
 const {lengths,A}=affineChart(row),n=A.length,q=lengths.length,budget=cap-q;if(n-4*budget<2)throw Error('ordinary-line injectivity unavailable');
 const old=lengths.map(x=>pp.mul(x,x)),rec=reducePalette(fac,old.map(x=>x.map(String))),{F,z,labels}=chooseField(rec,1009);
 const {plus,minus,times,div}=F,evalP=t=>F.evalPoly(t.map(x=>F.m(Number(x%BigInt(F.p)))),z),pins=A.map(evalP),oldSet=new Set(labels),base=new Set(pins);
 const K=field(rec.f),exactA=A.map(x=>K.coefficients(x.map(String))),exactL=rec.lengths.map(x=>K.coefficients(x));
 const square=x=>times(x,x),bank=new Map();let descriptors=0;
 for(let i=0;i<2+2*budget;i++)for(let j=i+1;j<2+2*budget;j++)for(let ai=0;ai<q;ai++)for(let bi=0;bi<q;bi++){
  const a=pins[i],b=pins[j],f=labels[ai],g=labels[bi],x=div(plus(minus(square(b),square(a)),minus(f,g)),times(2,minus(b,a))),h=minus(f,square(minus(x,a)));
  if(!h&&base.has(x))continue;const radial=pins.map(u=>plus(h,square(minus(x,u)))),fresh=[...new Set(radial.filter(v=>!oldSet.has(v)))];
  if(fresh.length>budget||radial.filter(v=>oldSet.has(v)).length<n-2*budget)continue;descriptors++;
  const key=x+','+h,slot=bank.get(key)||{x,h,fresh,double:!!h};bank.set(key,slot);
  if(!h&&!slot.double){const a=exactA[i],b=exactA[j],f=exactL[ai],g=exactL[bi];
   const diff=K.sub(K.mul(b,b),K.mul(a,a)),v=K.div(K.add(diff,K.sub(f,g)),K.mul(K.two,K.sub(b,a))),r=K.sub(v,a);
   if(!K.isZero(K.sub(f,K.mul(r,r))))slot.double=true;
  }
 }
 const items=[];for(const {x,h,fresh,double} of bank.values()){const y=F.sqrt(h);items.push({x,y,fresh});if(double)items.push({x,y:F.sub(0,y),fresh});}
 const kept=[];let maximum=n;
 function visit(start,set){maximum=Math.max(maximum,n+kept.length);
  for(let j=start;j<items.length;j++){const p=items[j],union=new Set([...set,...p.fresh]);
   for(const v of kept){const dx=F.sub(p.x,v.x),dy=F.sub(p.y,v.y),tag=F.add(F.mul(dx,dx),F.mul(dy,dy));if(!oldSet.has(tag))union.add(tag);}
   if(union.size<=budget){kept.push(p);visit(j+1,union);kept.pop();}
  }
 }visit(0,new Set());
 return {f:fac,p:F.p,z,descriptors,slots:items.length,maximum};
}
function gradeChart(row,cap){const projection=project(row,cap),grades=projection.factors.map(f=>gradeFactor(row,cap,f));
 return {projection,grades,maximum:Math.max(projection.genericUpper,...grades.map(g=>g.maximum))};}
module.exports={gradeFactor,gradeChart};
if(require.main===module){const [n,q,c,i]=process.argv.slice(2).map(Number);console.log(JSON.stringify(gradeChart(linePatterns(n,q).free[i],c)));}
