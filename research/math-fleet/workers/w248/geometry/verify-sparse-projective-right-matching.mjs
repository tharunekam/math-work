import assert from "node:assert/strict";
import {sparseRightMatch} from "./sparse-projective-right-matching.mjs";
function group(p,u=0) {
 const mod=x=>(x%p+p)%p,inv=Array(p).fill(0);inv[1]=1;for(let k=2;k<p;k++)inv[k]=(p-Math.floor(p/k)*inv[p%k]%p)%p;
 const enc=(a,b,c,d)=>((a*p+b)*p+c)*p+d,canon=(a,b,c,d)=>Math.min(enc(mod(a),mod(b),mod(c),mod(d)),enc(mod(-a),mod(-b),mod(-c),mod(-d)));
 const I=canon(1,0,0,1),queue=[I],map=new Map([[I,0]]),N=[],values=[];
 for(let i=0;i<queue.length;i++){
  let x=queue[i];const d=x%p;x=(x-d)/p;const c=x%p;x=(x-c)/p;const b=x%p,a=(x-b)/p;const denom=(c*u+d)%p;values.push(denom?(a*u+b)%p*inv[denom]%p:p);
  const z=[canon(a,a+b,c,c+d),canon(a,b-a,c,d-c),canon(b,-a,d,-c)];N.push(z.map(y=>{if(!map.has(y)){map.set(y,queue.length);queue.push(y);}return map.get(y);}));
 }
 const cycles=[],seen=new Uint8Array(N.length);
 for(let i=0;i<N.length;i++)if(!seen[i]){const cyc=[];let x=i;do{seen[x]=1;cyc.push(x);x=N[x][0];}while(x!==i);cycles.push(cyc);}
 return {p,N,values,cycles};
}
function verifyMask(g,A,construct=true){
 const {N,values,cycles}=g,Y=values.map(v=>A.includes(v)),used=new Int32Array(N.length).fill(-1);
 if(construct){
  for(let x=0;x<N.length;x++)if(Y[x]&&Y[N[x][0]]&&Y[N[x][1]]){
    const z=N[x][2];if(Y[z]||used[z]!==-1)throw Error("invalid rotation reservation");used[z]=x;
  }
 }
 function aug(x,seen,marks){
  for(let k=0;k<marks;k++){const y=N[x][k];if(Y[y]||seen.has(y))continue;seen.add(y);
   const z=used[y];if(z===-1||(!construct||N[z][2]!==y)&&aug(z,seen,marks)){used[y]=x;return true;}}
  return false;
 }
 let matched=0,required=0;for(const cyc of cycles)for(const x of cyc)if(Y[x]){required++;
  if(construct&&used[N[x][2]]===x)matched++;else if(aug(x,new Set,construct?2:3))matched++;
 }
 return [matched,required];
}
let state=17;const rnd=()=>((state=(Math.imul(1664525,state)+1013904223)>>>0)>>>5);
for(const p of [5,7,11,13,17,19,23,29,31]){
 let yes=0,no=0;
 for(let j=0;j<7;j++){
  const u=rnd()%p,g=group(p,u);
  for(let i=0;i<9;i++){
   const k=2+rnd()%Math.min(7,(p-1)/2),A=new Set;
   while(A.size<k)A.add(rnd()%(p+1));
   const mask=[...A],r=sparseRightMatch(p,u,mask,20),[a,b]=verifyMask(g,mask,false);
   assert.equal(r.pass,a===b);assert(r.pass||r.closed||r.volume);yes+=r.pass;no+=!r.pass;
  }
 }
 console.log(JSON.stringify({p,yes,no}));
}
