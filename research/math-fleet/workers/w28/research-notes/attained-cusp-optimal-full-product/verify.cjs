"use strict";
const assert=require("node:assert/strict");
function primesTo(n) {
 const composite=Array(n+1).fill(false), out=[];
 for(let i=2;i<=n;i++) if(!composite[i]){out.push(i);for(let j=i*i;j<=n;j+=i) composite[j]=true;}
 return out;
}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function rat(a,b){const d=gcd(a,b);return String(a/d)+"/"+String(b/d);}
function enumerate(Y,P,m) {
 const ps=primesTo(P),mark=new Set(ps.filter(p=>m%p===0)),den=ps.reduce((v,p)=>v*BigInt(p),1n);
 const phi=[...mark].reduce((v,p)=>v/BigInt(p)*BigInt(p-1),BigInt(m));
 let hit=0n,can=0n,pin=0n,forbiddenHits=0n,other=0n,overshoot=0n,forbiddenPairs=0;
 const edges=[];for(let i=0;i<ps.length;i++)for(let j=i+1;j<ps.length;j++){
  const p=BigInt(ps[i]),q=BigInt(ps[j]),y=BigInt(Y);
  if(p>y&&y*(p-1n)*(q-1n)<(y-1n)*p*q){edges.push([i,j]);forbiddenPairs++;}
 }
 for(let mask=0;mask<2**ps.length;mask++){
  let a=1n,b=1n,w=1n,canonical=true;
  for(let i=0;i<ps.length;i++){
   const num=ps[i],p=BigInt(num),bit=Boolean(mask&(1<<i));
   if(bit){a*=p-1n;b*=p;}else w*=p-1n;
   if(num<=Y&&bit!==mark.has(num)) canonical=false;
  }
  const y=BigInt(Y),M=BigInt(m);
  const inside=a*M<=phi*b && a*M*y>phi*b*(y-1n);
  if(canonical){pin+=w;if(inside)can+=w;else overshoot+=w;}
  else if(inside)other+=w;
  if(inside){hit+=w;if(edges.some(([i,j])=>(mask&(1<<i))&&(mask&(1<<j))))forbiddenHits+=w;}
 }
 assert.equal(can+other,hit);assert.equal(can+overshoot,pin);assert(forbiddenHits<=other);
 return {Y,P,m,masks:2**ps.length,pairTypes:forbiddenPairs,pinnedProbability:rat(pin,den),
 hitProbability:rat(hit,den),outsidePinnedGivenHit:rat(other,hit),overshootGivenPinned:rat(overshoot,pin),
 forbiddenGivenHit:rat(forbiddenHits,hit)};
}
const rows=[[7,37,1],[7,37,2],[11,43,1],[11,43,6],[13,47,1],[13,47,10],[19,53,6]].map((v)=>enumerate(...v));
console.log(JSON.stringify(rows,null,2));
