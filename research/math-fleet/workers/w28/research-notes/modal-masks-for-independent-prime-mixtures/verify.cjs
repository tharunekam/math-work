'use strict';
// node verify.cjs; all comparisons use integers.
const assert=require('node:assert/strict');
const n=4,N=1<<n,adj=Array.from({length:N},(_,m)=>Array.from({length:n},(_,i)=>m^(1<<i)).reduce((bits,k)=>bits|(1<<k),0));
const independent=[];
for(let e=0;e<1<<N;e++){
 let ok=true;for(let m=0;m<N;m++)if((e>>m&1)&&(e&adj[m])){ok=false;break}
 if(ok)independent.push(e);
}
const profiles=[];
for(let k=0;k<81;k++){
 let u=k;const q=[];for(let i=0;i<4;i++){q.push(1+u%3);u=Math.floor(u/3)}
 profiles.push(q);
}
profiles.push([0,4,0,4],[4,0,4,0],[0,2,4,1],[4,2,0,3]);
let checked=0;
for(const q of profiles){
 const modal=q.reduce((z,v,i)=>z|(v>2?1<<i:0),0);
 const mass=Array.from({length:N},(_,m)=>q.reduce((v,p,i)=>v*((m>>i)&1?p:4-p),1));
 assert.equal(mass.reduce((a,b)=>a+b,0),256);
 for(const e of independent){
  let ev=0;for(let m=0;m<N;m++)if(e>>m&1)ev+=mass[m];
  const off=ev-((e>>modal)&1)*mass[modal];
  assert(off<=256-ev);assert(256-mass[modal]<=2*(256-ev));checked++;
 }
}
// Exact parity extreme: Q(A)=1 for the even parity set, Q(m)=1/8 there;
// the uniform product has TV 1/2. A best 1-point list has error 7/8.
const ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47],Y=47;
function verifyWindow(xa,xb,widthN,widthD,cut){
 const e=new Set(),all=new Set();
 for(let m=0;m<1<<ps.length;m++){
  let a=1n,b=1n,top=false;
  for(let i=0;i<ps.length;i++)if((m>>i)&1){const p=BigInt(ps[i]);a*=p-1n;b*=p;if(ps[i]>=cut)top=true}
  const d=a*BigInt(xb)-b*BigInt(xa);
  if(d<0n||d*BigInt(widthD*Y)>BigInt(widthN*xb)*b)continue;
  all.add(m);if(!top)e.add(m);
 }
 let broadEdges=0,retainedEdges=0;
 for(const m of all)for(let i=0;i<ps.length;i++)if(!(m>>i&1)&&all.has(m^(1<<i)))broadEdges++;
 for(const m of e)for(let i=0;i<ps.length;i++)if(!(m>>i&1)&&e.has(m^(1<<i)))retainedEdges++;
 assert(e.size>0);assert.equal(retainedEdges,0);
 return {center:xa+'/'+xb,width:widthN+'/'+(widthD*Y),excludeAt:cut,broadMasks:all.size,retainedMasks:e.size,broadEdges,retainedEdges};
}
const examples=[verifyWindow(3,4,1,4,48),verifyWindow(5,8,2,1,12)];
assert(examples[1].broadEdges>0);
console.log(JSON.stringify({dimension:n,independentSets:independent.length,productProfiles:profiles.length,exactProductEventChecks:checked,finitePrefixThrough:Y,enumeratedEulerMasks:1<<ps.length,examples},null,2));
