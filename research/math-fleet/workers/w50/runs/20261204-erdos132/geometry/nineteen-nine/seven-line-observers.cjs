'use strict';
const {chooseField}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {linePatterns}=require('./seven-line-patterns.cjs');
function gradeLine(A,cap=8){
 const abs=x=>Math.abs(x),gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;};
 function rational(a,b){if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b)||!b)throw Error('rational range');
  const g=(b<0?-1:1)*gcd(a,b);return [a/g,b/g];}
 const label=new Set();for(const a of A)for(const b of A)if(a<b)label.add((b-a)**2);
 const old=[...label].sort((a,b)=>a-b),n=A.length,budget=cap-old.length,bank=new Map();
 if(n<2*budget)throw Error('too many fresh spokes for this observer rule');
 function inspect(x,d,height){
  if(height<0||!height&&A.some(a=>x===d*a))return;
  const h=rational(height,d*d),ax=rational(x,d),key=[...ax,...h].join(',');if(bank.has(key))return;
  const fresh=new Set();let observed=0;for(const a of A){const [u,v]=rational((x-d*a)**2+height,d*d);
   if(v===1&&label.has(u))observed++;else fresh.add(u+'/'+v);
  }if(observed>=n-2*budget&&fresh.size<=budget)bank.set(key,{x:ax,h,fresh:[...fresh]});
 }
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(const f of old)for(const g of old){
  const [x,d]=rational(A[j]**2-A[i]**2+f-g,2*(A[j]-A[i]));inspect(x,d,f*d*d-(x-d*A[i])**2);
 }
 if(n-2*budget<2){if(n-1<=budget)throw Error('singleton old spoke need not force a repeated spoke');
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(const a of A)for(const f of old){
   const [x,d]=rational(A[i]+A[j],2);inspect(x,d,f*d*d-(x-d*a)**2);
  }
 }
 let freeNoOldMaximum=0;
 if(n===2*budget&&A.every((x,i)=>x+A[n-1-i]===A[0]+A.at(-1))){
  const [xc,dc]=rational(A[0]+A.at(-1),2),offs=[...new Set(A.map(p=>(xc-dc*p)**2))];
  if(offs.length!==budget)throw Error('unexpected matched line axis');
  freeNoOldMaximum=2+gradeLine(A,old.length).maximum;
  const tags=new Set([...bank.values()].flatMap(slot=>slot.fresh));
  for(const tag of tags){const [u,v]=tag.split('/').map(Number);for(const off of offs){
   const [h,k]=rational(u*dc*dc-off*v,v*dc*dc);if(h<0)continue;
   const D=dc*k;inspect(xc*k,D,h*(D/k)*D);
  }}
 }
 const {F}=chooseField({f:[0,1],lengths:old.map(x=>[x])},1009),asResidue=([x,d])=>F.div(F.m(x),F.m(d)),pin=new Set(A.map(x=>F.m(x)+',0')),items=[],xyz=new Set(),oldP=new Set(old.map(F.m));
 const dist=(a,b)=>{const x=F.sub(a[0],b[0]),y=F.sub(a[1],b[1]);return F.add(F.mul(x,x),F.mul(y,y));};
 for(const item of bank.values()){const x=asResidue(item.x),h=asResidue(item.h),root=F.sqrt(h),other=F.sub(0,root);
  if(item.h[0]&&!root)throw Error('height vanishes in prime');
  for(const y of new Set([root,other])){const tag=x+','+y;if(pin.has(tag)||xyz.has(tag))throw Error('observer collision in residue');xyz.add(tag);
   const fresh=item.fresh.map(s=>asResidue(s.split('/').map(Number)));items.push({pt:[x,y],fresh});
  }
 }
 const kept=[],hist={};
 function visit(k,newTags){const m=n+kept.length;hist[m]=(hist[m]||0)+1;
  for(let j=k;j<items.length;j++){const item=items[j],tags=new Set([...newTags,...item.fresh].filter(z=>!oldP.has(z)));
   for(const p of kept){const z=dist(p,item.pt);if(!oldP.has(z))tags.add(z);}
   if(tags.size<=budget){kept.push(item.pt);visit(j+1,tags);kept.pop();}
  }
 }visit(0,new Set());
 
 return {A,old,budget,prime:F.p,baseSlots:bank.size,observerSlots:items.length,hist,...(freeNoOldMaximum?{freeNoOldMaximum}:{}),maximum:Math.max(freeNoOldMaximum,...Object.keys(hist).map(Number))};
}
function replay(n=7){return [n-1,n,n+1].filter(q=>q<=8).map(q=>{const r=linePatterns(n,q);if(r.free.length)throw Error('undischarged moving line pattern');return {q,statistics:r.statistics,grades:r.patterns.map(a=>gradeLine(a))};});}
module.exports={gradeLine,replay};
if(require.main===module)console.log(JSON.stringify(replay(Number(process.argv[2]||7))));
