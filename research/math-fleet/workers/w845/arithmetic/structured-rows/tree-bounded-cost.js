'use strict';
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
// Cost never decreases toward the root. Keep complete factor multisets and
// count all unordered labelled trees having that multiset and final weight.
function bounded(cap){
 const d=Array.from({length:512},()=>new Map());
 for(let i=0;i<9;i++)d[1<<i].set(String(i),{w:i+1,v:0,f:[],count:1,t:String(i+1)});
 for(let mask=1;mask<512;mask++)for(let l=(mask-1)&mask;l;l=(l-1)&mask){
  const r=mask^l;if(!r||l>r)continue;
  for(const a of d[l].values())for(const b of d[r].values()){
   const L=a.w/gcd(a.w,b.w)*b.w,w=2*L,v=a.v+b.v+L/a.w+L/b.w-2;if(v>cap)continue;
   const f=[...a.f,...b.f];if(a.w<L)f.push([a.w,L/a.w]);if(b.w<L)f.push([b.w,L/b.w]);
   f.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const key=w+'|'+f.map(z=>z.join(',')).join(';');
   const old=d[mask].get(key),count=a.count*b.count;
   if(old)old.count+=count;else d[mask].set(key,{w,v,f,count,t:'('+a.t+','+b.t+')'});
  }
 }
 return [...d[511].values()];
}
module.exports={bounded};
