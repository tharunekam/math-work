#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const N=65536, phi=new Uint32Array(N+1), prime=new Uint32Array(N+1), sf=new Uint8Array(N+1).fill(1);
for(let m=1;m<=N;m++)phi[m]=m;
for(let q=2;q<=N;q++)if(!prime[q]){
 for(let v=q;v<=N;v+=q){prime[v]=q;phi[v]-=phi[v]/q;}
 for(let v=q*q;v<=N;v+=q*q)sf[v]=0;
}
const out={integerLimit:N,centres:5,eligible:0,dyadicDivisorFibres:0,prescribedPrimeFibres:0,repeatedPrimeFamilies:0,largestFamily:0,divisorsAboveOne:0};
for(const [a,b] of [[1,4],[2,5],[1,2],[3,5],[3,4]]){
 const seen=new Map(),marked=new Map(),families=new Map();
 for(let m=2;m<=N;m++){
  if(!sf[m])continue;
  const K=b*phi[m]-a*m,p=prime[m],numer=b*m;
  if(K<=0||p*K>numer)continue;
  let Y=1;while(2*Y*K<numer)Y*=2;
  if(Y<4||Y*K>=numer||numer>2*Y*K)continue;
  out.eligible++;
  // D=sqrt(xY)/3, below the separation cutoff. Choose greatest admissible divisor.
  const key=Y+'/'+p;
  families.set(key,(families.get(key)||0)+1);
  for(const keep of [false,true]){
   const n=keep?m/p:m;
   let d=1;
   for(let v=1;v*v<=n;v++)if(n%v===0){
    if(9*b*v*v<=a*Y&&v>d)d=v;
    const e=n/v;if(9*b*e*e<=a*Y&&e>d)d=e;
   }
   // For tiny Y the lower cutoff is below 1, so omit that fibre.
   if(9*b*d*d>a*Y)continue;
   if(d>1)out.divisorsAboveOne++;
   assert.equal(n%d,0);
   const map=keep?marked:seen, f=Y+'/'+(keep?p+'/':'')+n/d;
   assert.ok(!map.has(f)||map.get(f)===m);
   map.set(f,m);
  }
 }
 out.dyadicDivisorFibres+=seen.size;out.prescribedPrimeFibres+=marked.size;
 for(const k of families.values()){if(k>1)out.repeatedPrimeFamilies++;out.largestFamily=Math.max(out.largestFamily,k);}
}
assert.ok(out.largestFamily>1&&out.divisorsAboveOne>0);
console.log(JSON.stringify(out));
