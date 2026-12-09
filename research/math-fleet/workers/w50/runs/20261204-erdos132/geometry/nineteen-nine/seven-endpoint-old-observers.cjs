'use strict';
const {chooseField,place}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
function singletonObservers(word,rec){
 const oldCount=rec.lengths.length,n=7,budget=8-oldCount;if(budget<0||budget>1)throw Error('seven or eight internal labels required');
 const D=Array.from({length:n},()=>Array(n).fill(-1));let ci=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=word[ci++];
 const K=field(rec.f),q=rec.lengths.map(t=>K.coefficients(t));
 for(let x=0;x<q.length;x++){if(K.isZero(q[x])||q.slice(0,x).some(y=>K.eq(y,q[x])))return {empty:'degenerate host length'};}
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const A=q[D[a][b]],B=q[D[a][c]],C=q[D[b][c]],L=K.sub(K.add(A,B),C);if(K.eq(K.mul(K.four,K.mul(A,B)),K.mul(L,L)))return {empty:'collinear host triangle'};}
 let minimum=1009;
 for(let attempt=0;attempt<60;attempt++){
  const {F,z,labels}=chooseField(rec,minimum),{plus,minus,times,div}=F;minimum=F.p+2;
  let shape;try{shape=place(word,labels,F);}catch(e){if(e.message==='bad Gram placement')return {empty:'Gram identity contradiction',prime:F.p,root:z};throw e;}
  const {A,B,C,pins,dist}=shape;
  const norm=x=>dist(x,[0,0]),old=new Set(labels),bank=new Map(),centerSlots=[],base=new Set(pins.map(x=>x.join(',')));let singular=false;
  function radial(x,needed){const spoke=pins.map(p=>dist(x,p)),fresh=[...new Set(spoke.filter(v=>!old.has(v)))];if(fresh.length>budget)return null;if(needed&&spoke.filter(v=>old.has(v)).length<n-2*budget)return null;return fresh;}
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
   function side(j){let x=minus(pins[j][0],pins[a][0]),y=minus(pins[j][1],pins[a][1]);return [times(2,plus(times(A,x),times(C,y))),times(2,plus(times(C,x),times(B,y))),minus(norm(pins[j]),norm(pins[a]))];}
   const [u,v,s]=side(b),[w,h,t]=side(c),det=minus(times(u,h),times(v,w));if(!det){singular=true;continue;}
   function solve(z0,z1,z2){const l=plus(s,minus(z0,z1)),r=plus(t,minus(z0,z2));return [div(minus(times(l,h),times(v,r)),det),div(minus(times(u,r),times(l,w)),det)];}
   if(budget){const x=solve(0,0,0),fresh=radial(x,false);if(fresh)centerSlots.push({x,fresh,triangle:[a,b,c]});}
   if(c>=3+2*budget)continue;
   for(const f of labels)for(const g of labels)for(const k of labels){
    const x=solve(f,g,k),tag=x.join(',');if(base.has(tag)||bank.has(tag)||dist(pins[a],x)!==f)continue;const fresh=radial(x,true);if(fresh)bank.set(tag,{x,fresh});
   }
  }if(singular)continue;
  const bankRows=[...bank.values()],items=[...bankRows,...centerSlots],keep=pins.slice();
  let max=n;
  function visit(pos,extra){max=Math.max(max,keep.length);if(max>=15)return;
   for(let j=pos;j<items.length;j++){const b=items[j],nr=new Set([...extra,...b.fresh]);for(const y of keep){const v=dist(b.x,y);if(!old.has(v))nr.add(v);}if(nr.size<=budget){keep.push(b.x);visit(j+1,nr);keep.pop();}}
  }
  visit(0,new Set());return {prime:F.p,root:z,basis:shape.basis,ordinary:bankRows.length,centerSlots:centerSlots.length,maximumThrough15:max};
 }
 throw Error('no reduction retaining all host triangles');
}
module.exports={singletonObservers};
