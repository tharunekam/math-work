"use strict";
function assert(test){if (!test) throw Error("verification failed");}
function firstReturn(a,b,N){
  const f=Array(N+1).fill(0n);
  f[2]=a*a;
  for(let j=3;j<=N;++j) f[j]=2n*a*a*b**BigInt(j-2);
  f[4]+=b**4n;
  return f;
}
function sequence(f){
  const p=Array(f.length).fill(0n); p[0]=1n;
  for(let n=1;n<p.length;++n)
    for(let j=2;j<=n;++j) p[n]+=f[j]*p[n-j];
  return p;
}
function direct(n,a,b){
  const dp=Array(2**n).fill(0n), count=new Uint8Array(2**n); dp[0]=1n;
  for(let mask=1;mask<dp.length;++mask){
    const i=(count[mask]=count[mask&(mask-1)]+1)-1;
    for(let bits=mask;bits;bits&=bits-1){
      const bit=bits&-bits, d=Math.abs(i-(31-Math.clz32(bit)));
      dp[mask]+=(d===1?a:d===2?b:0n)*dp[mask^bit];
    }
  }
  return dp.at(-1);
}
const f=firstReturn(2n,1n,57),g=firstReturn(1n,2n,57);
const p=sequence(f),q=sequence(g);
for(let n=0;n<=13;++n) {
  assert(p[n]===direct(n,2n,1n)); assert(q[n]===direct(n,1n,2n));
}
const R=17n,T=6n;
const slack=R**4n*(R-2n*T)-16n*T**4n*(R-2n*T)-T*T*R*R*(R+2n*T);
assert(slack>0n);
let excess=-(R**5n);
for(let j=2;j<=5;++j)excess+=f[j]*T**BigInt(j)*R**BigInt(5-j);
assert(excess===47503n);
const equal=[];
for(let n=0;n<53;++n) {
  assert(p[n]>=q[n]); if(p[n]===q[n])equal.push(n);
}
assert(equal.join(",")==="0,1,4");
for(let n=53;n<=57;++n)assert(p[n]*T**BigInt(n)>R**BigInt(n));
console.log(JSON.stringify({directThrough:13,recurrenceComparedThrough:52,equal,upperBoundSlack:String(slack),lowerBoundExcess:String(excess),lowerInductionBase:[53,57]},null,2));
