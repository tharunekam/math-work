'use strict';
// Run with Node. Finite checks of the structural steps in GlobalSignedNearParentWithSkeleton.md.
function requireIt(v,reason){if(!v)throw Error(reason);}
function good(a,h){
 const sums=new Set();
 function visit(i,k,t){
  if(k===0){if(sums.has(t))return false;sums.add(t);return true;}
  for(let j=i;j<a.length;j++)if(!visit(j,k-1,t+a[j]))return false;
  return true;
 }
 return visit(0,h,0);
}
function gaps(a){const m=new Map();for(let j=0;j<a.length;j++)for(let i=0;i<j;i++){
 const x=a[j]-a[i];requireIt(!m.has(x),'non-Sidon source');m.set(x,[a[i],a[j]]);
}return m;}
function pairs(a){const m=new Map();for(let j=0;j<a.length;j++)for(let i=0;i<=j;i++){
 const x=a[i]+a[j];requireIt(!m.has(x),'non-Sidon sums');m.set(x,[a[i],a[j]]);
}return m;}
const cent=(x,p)=>{const y=x%p;return y>p/2?y-p:y;};
const cores=[];let checkedCorePairs=0,checkedCoreSiteGaps=0,apertures=0;
for(const [p,num,den] of [[11,131,11],[29,197,17],[97,233,19]]){
 const B=64*p,L=65536*p**3;
 const input=Array.from({length:(p-1)/2},(_,i)=>{const t=i+1;return L+B*B*t+B*cent(t**3,p)+(t*t%p);});
 requireIt(good(input,3),'true core');
 const ps=[...pairs(input).keys()].sort((a,b)=>a-b);
 for(let j=1;j<ps.length;j++){requireIt(ps[j]-ps[j-1]>=60*p,'pair-sum gap');checkedCorePairs++;}
 for(let j=1;j<input.length;j++){requireIt(input[j]-input[j-1]>=4000*p*p,'core spacing');checkedCoreSiteGaps++;}
 const image=input.map(x=>Math.floor(num*x/den));requireIt(good(image,3),'true rounded core');cores.push(...image);
 for(let i=0;i<input.length;i++)for(let j=0;j<i;j++)for(const h of [1,3,11,29]){
   const raw=input[i]-input[j], actual=image[i]-image[j];
   for(const offset of [-h,0,h]){
     const b=actual+offset;
     requireIt(Math.abs(den*b-num*raw)<=den*(h+1),'rounded ratio capture');
     apertures++;
   }
 }
}
requireIt(good(cores,3),'joint independently rounded test cores');
let retained=0,removed=0,rawMixed=0,postMixed=0,allTypeChecks=0,ordinaryTags=0,signedTags=0;
const F=[7,14,35,98];requireIt(good(F,3),'finite signed skeleton');
const df=gaps(F), sf=pairs(F), T=2;
for(let seed=0;seed<60;seed++){
 const B=[];
 for(let i=0;i<148;i++){
   const z=1+(37*i+7*seed)%149;
   if(!B.includes(z)&&good([...B,z],2))B.push(z);
 }
 B.sort((a,b)=>a-b);
 const db=gaps(B),sb=pairs(B),del=new Set(),bad0=0;
 for(const d of df.keys())if(db.has(d))del.add(db.get(d)[1]);
 for(const b of B){
   for(const g of [...df.keys(),...sf.keys()])if(Math.abs(b-g)<=T){del.add(b);rawMixed++;}
 }
 for(const f of F)for(const mp of [db,sb])for(const [g,a] of mp)if(Math.abs(f-g)<=T){del.add(a[1]);rawMixed++;}
 const BG=B.filter(x=>!del.has(x));retained+=BG.length;removed+=del.size;
 const Y=[...BG.map(x=>({x,type:1,n:32*x+5})),...F.map(x=>({x,type:0,n:32*x+1}))];
 requireIt(good(Y.map(s=>s.n),2),'purged tagged parent is not Sidon');
 for(let i=0;i<Y.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<Y.length;k++){
   const [a,b,c]=[Y[i],Y[j],Y[k]],colors=a.type+b.type+c.type;
   const sum=a.n+b.n+c.n, ordResidue=((sum%32)+32)%32;
   requireIt((ordResidue===15)===(colors===3),'ordinary pure-background tag');ordinaryTags++;
   if(k===i||k===j)continue;
   const z=a.n+b.n-c.n,r=((z%32)+32)%32;
   requireIt((r%4)===1 && (ordResidue%4)===3,'cross-family separation');signedTags++;
   if(colors===0||colors===3)continue;
   requireIt((r===5)===(a.type+b.type===1&&c.type===0),'mixed hazard classification');
   allTypeChecks++;if(Math.abs(a.x+b.x-c.x)<=T)postMixed++;
 }
}
requireIt(rawMixed>0&&postMixed===0,'full signed prefix purge');
console.log(JSON.stringify({roundedSites:cores.length,checkedCorePairs,checkedCoreSiteGaps,apertures,
  retained,removed,rawMixed,postMixed,allTypeChecks,ordinaryTags,signedTags}));