"use strict";
function suggest(placed,iterations=100){
 const n=placed.length,used=new Set(placed.filter(Boolean));
 const free=Array.from({length:n-1},(_,i)=>i+1).filter(d=>!placed[d]);
 const logs=Array.from({length:n-1},(_,i)=>i+1).filter(k=>!used.has(k)).map(Math.log);
 if(free.length!==logs.length)throw Error("placement");
 const avg=logs.reduce((s,x)=>s+x,0)/Math.max(1,logs.length);
 const x=placed.map((v,d)=>!d?0:v?Math.log(v):avg),scale=Array(n).fill(1/n),scores=[];
 for(let t=0;t<iterations;t++){
   const a=x.map((v,d)=>d?Math.exp(v):0);
   for(let b=0;b<12;b++){
     const next=scale.map((u,i)=>{let sum=0;for(let j=0;j<n;j++)sum+=a[Math.abs(i-j)]*scale[j];return Math.sqrt(u/sum);});
     for(let i=0;i<n;i++)scale[i]=next[i];
   }
   const w=a.map((v,d)=>{let sum=0;for(let i=0;i<n-d;i++)sum+=scale[i]*scale[i+d];return 2*v*sum;});
   free.sort((a,b)=>w[b]-w[a]);
   const step=2/(t+3);for(let i=0;i<free.length;i++)x[free[i]]+=(logs[i]-x[free[i]])*step;
 }
 return x.map((v,d)=>d?Math.round(4096*Math.exp(v)):0);
}
module.exports={suggest};