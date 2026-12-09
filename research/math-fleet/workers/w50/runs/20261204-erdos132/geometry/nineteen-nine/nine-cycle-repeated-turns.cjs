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
 const old=[],word=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const [a,b]=pins[i],[c,d]=pins[j],
  L=add(square(sub(a,c)),scale(square(sub(b,d)),3));let k=old.findIndex(x=>x.join(',')===L.join(','));
  if(k<0){k=old.length;old.push(L);}word.push(k);}
 if(old.length!==7)throw Error('generic orbit word '+old.length);
 const perms=[0,1,2].map(t=>pins.map((_,i)=>Math.floor(i/3)*3+(i%3+t)%3));
 function images(x,y,h){const q=cm([x,y],omega),v=cm(q,omega);return [[x,y,h],[...q,scale(h,2)],[...v,scale(h,4)]];}
 return {pins,old,word,form:[1n,0n,3n],perms,images};
}
module.exports={model};
