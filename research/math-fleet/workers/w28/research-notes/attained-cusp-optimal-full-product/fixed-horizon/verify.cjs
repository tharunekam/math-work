"use strict";
const assert=require("node:assert/strict");
function primes(a,b){const out=[];for(let p=a+1;p<=b;p++){let ok=true;for(let j=2;j*j<=p;j++)if(p%j===0){ok=false;break;}if(ok)out.push(p);}return out;}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function fraction(a,b){let d=gcd(a,b);return (a/d)+"/"+(b/d);}
function test(Y,T,P){
 const ps=primes(Y,P),front=ps.filter(p=>p<=T),n=front.length,q=Array(2**n).fill(0n);
 for(let mask=0;mask<2**ps.length;mask++){
  let a=1n,b=1n,weight=1n;
  for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]);if(mask&(1<<i)){a*=p-1n;b*=p;}else weight*=p-1n;}
  if(BigInt(Y)*a>BigInt(Y-1)*b)q[mask&((1<<n)-1)]+=weight;
 }
 const sum=q.reduce((a,b)=>a+b,0n),one=front.map((_,i)=>q[1<<i]);
 const rd=one.reduce((v,qi)=>v*(q[0]+qi),1n),rn=[];
 for(let mask=0;mask<2**n;mask++)rn.push(one.reduce((v,qi,i)=>v*((mask&(1<<i))?qi:q[0]),1n));
 assert.equal(rn.reduce((a,b)=>a+b,0n),rd);
 for(let i=0;i<n;i++)assert.equal(q[1<<i]*rn[0],q[0]*rn[1<<i]);
 let totalDiff=0n,forbid=0n,edgeCount=0;const edges=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  let p=BigInt(front[i]),s=BigInt(front[j]);
  if(BigInt(Y)*(p-1n)*(s-1n)<=BigInt(Y-1)*p*s){edges.push((1<<i)|(1<<j));edgeCount++;}
 }
 for(let mask=0;mask<2**n;mask++){
  const v=rn[mask]*sum-q[mask]*rd;totalDiff+=v>0n?v:0n;
  if(edges.some(e=>(mask&e)===e)){assert.equal(q[mask],0n);forbid+=rn[mask];}
 }
 assert(totalDiff>=forbid*sum);
 return {Y,T,P,tailMasks:2**ps.length,visibleStates:2**n,forbiddenPairTypes:edgeCount,
 productMassOnForbidden:fraction(forbid,rd),tvToSingletonOddsProduct:fraction(totalDiff,sum*rd)};
}
console.log(JSON.stringify([[7,14,37],[7,28,37],[11,22,47],[11,33,47],[13,26,53],[13,39,53],[19,38,59]].map(row=>test(...row)),null,2));
