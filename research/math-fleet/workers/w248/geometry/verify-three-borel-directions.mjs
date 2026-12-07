function group(p) {
 const mod=x=>(x%p+p)%p,inv=Array(p).fill(0);inv[1]=1;for(let k=2;k<p;k++)inv[k]=(p-Math.floor(p/k)*inv[p%k]%p)%p;
 const enc=(a,b,c,d)=>((a*p+b)*p+c)*p+d,canon=(a,b,c,d)=>Math.min(enc(mod(a),mod(b),mod(c),mod(d)),enc(mod(-a),mod(-b),mod(-c),mod(-d)));
 const I=canon(1,0,0,1),queue=[I],map=new Map([[I,0]]),N=[],values=[];
 for(let i=0;i<queue.length;i++){
  let x=queue[i];const d=x%p;x=(x-d)/p;const c=x%p;x=(x-c)/p;const b=x%p,a=(x-b)/p;values.push(d?b*inv[d]%p:p);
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
import assert from "node:assert/strict";
for(const p of [2,3,5,7,11,13,17,19]){
 const g=group(p),k=Math.min(3,Math.floor((p+1)/2));let masks=0;
 function rec(A,start){
  if(A.length===k){const [matched,needed]=verifyMask(g,A,p>=7);
   assert.equal(matched,needed);masks++;return;}
  for(let a=start;a<=p;a++)rec([...A,a],a+1);
 }
 rec([],0);
 if(p>=7){
  const A=[p-1,0,1,(p-1)/2],occupied=g.values.map(v=>A.includes(v));
  for(let i=0;i<g.N.length;i++)if(occupied[i])assert(g.N[i].some(j=>!occupied[j]));
  const [matched,needed]=verifyMask(g,A,false);assert(matched<needed);
 }
 console.log(JSON.stringify({prime:p,group:g.N.length,width:k,masks}));
}
