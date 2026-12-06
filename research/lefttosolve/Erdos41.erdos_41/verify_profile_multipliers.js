"use strict";
function ensure(t,e){if(!t)throw Error(e);}
function egcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function inv(x,m){let a=x,b=m,s=1n,t=0n;while(b){const k=a/b;[a,b]=[b,a-k*b];[s,t]=[t,s-k*t];}ensure(a===1n,"nonunit");return (s%m+m)%m;}
function discrepancy(a,v){const b=a.slice().sort((x,y)=>x-y),q=a.length;let d=0;
  for(let i=0;i<q;i++)d=Math.max(d,Math.abs(b[i]/v-i/q),Math.abs((i+1)/q-b[i]/v));return d;}
function peak(a,v,K){let max=0;for(let k=1;k<=K;k++){let real=0,imag=0;
  for(const x of a){const t=2*Math.PI*k*x/v;real+=Math.cos(t);imag+=Math.sin(t);}
  max=Math.max(max,Math.hypot(real,imag)/a.length);}return max;}
function modularAudit(a,v){const sums=new Map();let pairs=0;
  for(let i=0;i<a.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const s=(a[i]+a[j]+a[k])%v,w=i===k?1:i===j||j===k?3:6;
    ensure(!sums.has(s),"modular B3 collision");sums.set(s,w);pairs+=w*w;
  }
  const q=a.length;ensure(pairs===6*q**3-9*q*q+4*q,"incorrect cyclic sixth moment");
  return sums.size;}
let charts=0,checkedSums=0,candidates=0,maxBest=0;const largest=[];
for(const q of [19,31,73,127,257,509,1009]) {
  const v=100*q**3,V=BigInt(v),F=[0,1,4];
  const R=Array.from({length:q},(_,a)=>18*q**3+q+9*q*q*a+3*q*(a*a%q)+a**3%q);
  if(q<=127)checkedSums+=modularAudit(R,v);
  let best=discrepancy(R,v),uBest=1,mode=peak(R,v,8);
  for(let u=1;12*u<q;u++) {
    if(egcd(BigInt(u),V)!==1n)continue;
    candidates++;const z=inv(BigInt(u),V);
    const a=R.map(x=>Number(z*BigInt(x)%V));
    if(q<=73 && u>1)checkedSums+=modularAudit(F.concat(a),v);
    const d=discrepancy(a,v);if(d<best){best=d;uBest=u;mode=peak(a,v,8);}
  }
  if(q>=127)ensure(best<0.5,"no improved physical spread");
  maxBest=Math.max(maxBest,best);charts++;
  if(q>=257)largest.push({q,uBest,intervalDiscrepancy:best,first8ModePeak:mode});
}
console.log(JSON.stringify({charts,checkedSums,candidates,largest}));
