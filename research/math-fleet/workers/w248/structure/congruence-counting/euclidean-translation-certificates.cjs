'use strict';
const {smallK}=require('./verify-principal-and-cusp-through-50.cjs');
const mod=(x,n)=>(x%n+n)%n;
function frame(n,z,x,trace=false){
 const a=1+n*x,c=n*z;let u=a,v=c,p=1,r=0,cost=0;const qs=trace?[]:null;
 while(v){const q=Math.round(u/v);if(trace)qs.push(q);cost+=Math.abs(q)+1;
  const w=u-q*v,s=p-q*r;u=-v;v=w;p=-r;r=s;
 }
 if(Math.abs(u)!==1)return null;
 const d=u*p,b=(a*d-1)/c;
 if(!Number.isSafeInteger(b)||mod(d,n)!==1)throw Error('bad modular frame');
 return {b,cost,qs};
}
function check(n,k,z,x,tail,claimed){
 const f=frame(n,z,x,true),mm=x=>mod(x,n);let a=1,b=0,c=0,d=1;
 for(const q of f.qs){const v=mm(b+a*q),w=mm(d+c*q);[a,b,c,d]=[mm(-v),a,mm(-w),c];}
 b=mm(b+a*tail);d=mm(d+c*tail);const sign=a===1?1:a===n-1?-1:0;
 if(!sign||c||a!==d||b!==mm(sign*k)||!f.qs.length||claimed!==f.cost+Math.abs(tail))throw Error('invalid mixed spelling '+[n,k,z,x,tail,claimed]);
}
function level(n,ks,opts={}){
 const base=new Int32Array(n),zs=new Int16Array(n),xs=new Int16Array(n);const inf=1e9;base.fill(inf);
 let pending=ks,short=0,equal=0,visited=0,frames=0,maxLength=0,sumLength=0,prev=0;
 for(const end of [1,2,4,8,16,32,64,128,230]){if(!pending.length)break;
  for(let z=prev+1;z<=end;z++)for(let x=-z;x<=z;x++){
   visited++;const f=frame(n,z,x);if(!f)continue;frames++;const i=mod(f.b,n);
   if(f.cost<base[i]){base[i]=f.cost;zs[i]=z;xs[i]=x;}
  }prev=end;
  const dist=base.slice(),arg=Int32Array.from({length:n},(_,i)=>i);
  function relax(i,j){if(dist[j]+1<dist[i]){dist[i]=dist[j]+1;arg[i]=arg[j];}}
  for(let t=0;t<2;t++)for(let i=0;i<n;i++)relax(i,(i+n-1)%n);
  for(let t=0;t<2;t++)for(let i=n-1;i>=0;i--)relax(i,(i+1)%n);
  const next=[];for(const k of pending){if(dist[k]>k){next.push(k);continue;}
   const i=arg[k],z=zs[i],x=xs[i];let tail=mod(k-i,n);if(2*tail>n)tail-=n;
   if(base[i]+Math.abs(tail)!==dist[k])throw Error('cyclic transform');
   check(n,k,z,x,tail,dist[k]);if(dist[k]===k)equal++;else short++;maxLength=Math.max(maxLength,dist[k]);sumLength+=dist[k];
  }pending=next;
 }return {short,equal,visited,frames,maxLength,sumLength,difficult:pending};
}
function census(catalogue,start=0,end=Infinity){
 const rows=[];for(const [n,entries] of catalogue.powers.slice(start,end)){const A=new Set(entries.map(([e])=>e)),ks=[];let candidates=0,volume=0;
  for(let k=27;200*k<=93*n;k++){if(![-1,0,1].some(h=>{const q=mod(2*k+h,n);return A.has(Math.min(q,n-q));}))continue;
   candidates++;if(smallK(n,k).diameterTooLarge)volume++;else ks.push(k);
  }rows.push({n,candidates,volume,...level(n,ks)});
 }return {start,end:Math.min(end,catalogue.powers.length),rows};
}
if(require.main===module){const {powerCensus}=require('./verify-opposite-cusp-candidates.cjs'),{denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
 const c=powerCensus(50,1341,denseCongruenceClasses);console.log(JSON.stringify(census(c,Number(process.argv[2]||0),Number(process.argv[3]||Infinity))));}
module.exports={frame,check,level,census};
