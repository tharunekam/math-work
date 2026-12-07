#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const N=140000, phi=new Uint32Array(N+1), largest=new Uint32Array(N+1), rank=new Uint8Array(N+1), sf=new Uint8Array(N+1).fill(1);
for(let n=1;n<=N;n++)phi[n]=n;
for(let q=2;q<=N;q++)if(!largest[q]){
 for(let n=q;n<=N;n+=q){largest[n]=q;phi[n]-=phi[n]/q;rank[n]++;}
 for(let n=q*q;n<=N;n+=q*q)sf[n]=0;
}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function bin(numer,den){let Y=1;while(2*Y*den<numer)Y*=2;return Y;}
const out={ordinaryCentres:5,integerLimit:N,eligible:0,samePrimePairs:0,equalRatios:0,subunitCollision:[]};
for(const [a,b] of [[1,4],[2,5],[1,2],[3,5],[3,4],[13104,14089]]){
 const fam=new Map();
 for(let m=2;m<=N;m++){
  if(!sf[m])continue;
  const p=largest[m], n=m/p, K=b*phi[m]-a*m;
  if(K<=0||p*K>b*m)continue;
  const Y=bin(b*m,K);if(Y<4)continue;
  out.eligible++;
  assert.ok(Y*K<b*m&&b*m<=2*Y*K);
  const key=Y+'/'+p, past=fam.get(key)||[];
  for(const [v,k0] of past){
   const det=phi[v]*n-phi[n]*v;
   if(det===0)out.equalRatios++;
   assert.ok(det!==0);
   const common=2**Math.max(0,Math.min(rank[v],rank[n])-1);
   assert.equal(Math.abs(det)%common,0);
   assert.equal(BigInt(b)*BigInt(p-1)*BigInt(det),BigInt(k0)*BigInt(n)-BigInt(K)*BigInt(v));
   out.samePrimePairs++;
  }
  past.push([n,K]);fam.set(key,past);
  if(a===13104&&p===73&&(n===1247||n===1633)){
   const W=b*phi[n]-a*n;
   assert.equal(K,73584);assert.equal(Y,16384);
   assert.ok(W>K&&K>0&&p>largest[n]);
   const dg=gcd(K,W);
   out.subunitCollision.push({parent:n,terminal:m,phiParent:phi[n],offset:(K/dg)+'/'+(W/dg),integerDefect:K});
  }
 }
}
assert.equal(out.subunitCollision.length,2);assert.equal(out.equalRatios,0);
console.log(JSON.stringify(out));
