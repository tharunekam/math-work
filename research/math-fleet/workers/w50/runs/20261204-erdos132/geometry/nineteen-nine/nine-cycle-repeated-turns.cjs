'use strict';
const {add,sub,mul,scale,square,one,S}=require('../../certificates/nine-core-nine/moving520/polynomial.js');
// s=(1+t sqrt(-3))/(1-t sqrt(-3)). Multiply by the squared denominator.
function model(){
 const cp=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],cm=(a,b)=>[sub(mul(a[0],b[0]),scale(mul(a[1],b[1]),3)),add(mul(a[0],b[1]),mul(a[1],b[0]))],
  cs=(a,m)=>[scale(a[0],m),scale(a[1],m)];
 const num=[one,S],dd=[one,scale(S,-1)],dd2=cm(dd,dd),nd=cm(num,dd),nn=cm(num,num);
 const A0=cs(cp(cp(dd2,nd),nn),2),f=[[-3n],one];
 const A1=cp(A0,cm(f,dd2)),A2=cp(A0,cm(f,cp(dd2,nd)));
 const omega=[[-1n],one],pins=[];for(const a of [A0,A1,A2]){
   pins.push(cs(a,4),cs(cm(a,omega),2),cm(cm(a,omega),omega));
 }
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a, g=pins.flat(2).reduce(gcd,0n);
 for(const xy of pins)for(let k=0;k<2;k++)xy[k]=xy[k].map(v=>v/g);
 const old=[],word=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const [a,b]=pins[i],[c,d]=pins[j],
  L=add(square(sub(a,c)),scale(square(sub(b,d)),3));let k=old.findIndex(x=>x.join(',')===L.join(','));
  if(k<0){k=old.length;old.push(L);}word.push(k);}
 if(old.length!==7)throw Error('generic orbit word '+old.length);
 const perms=[0,1,2].map(t=>pins.map((_,i)=>Math.floor(i/3)*3+(i%3+t)%3));
 function images(x,y,h){const q=cm([x,y],omega),v=cm(q,omega);return [[x,y,h],[...q,scale(h,2)],[...v,scale(h,4)]];}
 return {pins,old,word,form:[1n,0n,3n],perms,images};
}
function run(){
 const m=model(),{observerProjection}=require('../../certificates/eight-core-nine/moving/observer-projection.js');
 const {genericGrade,factor7}=require('../../certificates/eight-core-nine/moving/generic-extensions.js');
 const {fieldRecord}=require('../../certificates/eight-core-nine/moving/grade.js');
 const {candidates,grade}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
 const {verifyFibers}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
 const projections=observerProjection(m,8),family=genericGrade(m,projections,8),factors=new Map();
 for(const p of family.exceptional)for(const f of factor7(p.map(BigInt)))factors.set(f.join(','),f.map(String));
 const rows=[];for(const f of factors.values()){const record=fieldRecord(m,f);let prime=100003,ok=false;
  for(let j=0;j<12&&!ok;j++){const cell=candidates(m.word,record,prime);try{const injectivity=verifyFibers(m.word,record,cell);
   rows.push({f,prime:cell.p,root:cell.z,injectivity,eight:grade(cell,23,8),nine:grade(cell,23,9)});ok=true;
  }catch(e){if(!/collaps|collid|mismatch|singular modular divisor/.test(String(e)))throw e;prime=cell.p+1;}}
  if(!ok)throw Error('no faithful reduction');}
 return {generic:family.max,descriptors:projections.generic.length,rows};
}
module.exports={model,run};if(require.main===module)console.log(JSON.stringify(run()));
