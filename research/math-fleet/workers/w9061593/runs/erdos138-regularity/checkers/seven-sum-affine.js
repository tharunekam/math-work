"use strict";
const sum=a=>a.reduce((u,v)=>u+v,0n),max=a=>a.reduce((u,v)=>u>v?u:v,0n),abs=x=>x<0n?-x:x,ss=a=>sum(a.map(x=>x*x));
const frac=(n,d)=>({n,d}),plus=(a,b)=>frac(a.n*b.d+b.n*a.d,a.d*b.d),mul=(n,a)=>frac(n*a.n,a.d),le=(a,b)=>a.n*b.d<=b.n*a.d;
let general=0,both=0,glob=0,nonuniform=0,largestFailure=0;let witness=null;
function check(B){
 const p=B.length, P=BigInt(p), mod=x=>(x%p+p)%p,I=Array.from({length:p},(_,i)=>i),S=l=>I.map(l),T=sum(B.map(sum));
 const cn=(a,b)=>S(x=>S(v=>{let r=0n;for(const y of I)for(const w of I)r+=a[y][w]*b[mod(x-y)][mod(v-w)];return r;}));
 const power=n=>{let z=S(x=>S(y=>BigInt(x===0&&y===0)));for(let i=0;i<n;i++)z=cn(z,B);return z};
 const b8=power(8),M8=b8.map(sum),C=ss(M8),bad=C-sum(b8.map(ss)),common=S(x=>b8[x].findIndex(v=>v===max(b8[x]))),fail8=T**8n-sum(b8.map(max));
 if(fail8**2n>P*bad)throw Error("mode lifting");
 const M7=power(7).map(sum),D7=S(x=>sum(S(y=>M7[y]*M7[mod(y+x)]))),R14=frac(P*ss(M7)-T**14n,T**14n),eta=frac(bad,C);
 const tv=(law,n)=>frac(sum(law.map(x=>abs(P*x-n))),2n*P*n);
 const eps=frac(fail8,T**8n),t=tv(M7,T**7n),t2=tv(D7,T**14n);
 let kN=0n;for(const a of I)for(const b of I)for(const u of I)for(const v of I)if(B[a][u]&&B[b][v])for(const x of I)
  if(mod(common[mod(x+b-a)]-common[x])!==mod(v-u))kN+=B[a][u]*B[b][v];
 const k=frac(kN,P*T*T),kb=plus(mul(2n,eps),t);if(!le(k,kb))throw Error("paired seven-sum transfer");
 const dvec=S(d=>S(v=>BigInt(I.filter(x=>mod(common[mod(x+d)]-common[x])===v).length)));
 const actual=frac(sum(dvec.map(row=>P**2n-ss(row))),P**3n), cap=plus(mul(14n,k),t2);
 if(!le(actual,cap))throw Error("two paths and uniformization");
 if(le(eta,frac(1n,1n<<43n))&&le(R14,frac(1n,1n<<30n))){
   both++;let best=0n;
   for(const a of I)for(const b of I){const weight=sum(S(x=>B[x][mod(a*x+b)]));if(weight>best)best=weight;}
   if(100n*(T-best)>T)throw Error("global affine agreement");
   if(le(plus(k,mul(34n,actual)),frac(1n,100n)))glob++;
   const M=B.map(sum);if(M.some(x=>x!==M[0]))nonuniform++;
   if(!witness && T!==best)witness={p,totalMarkedMultiplicity:T.toString(),bestAffineMultiplicity:best.toString(),trueExceptions:(T-best).toString(),seventhSumPhysicalVariationNotZero:t.n!==0n};
 }
 largestFailure=Math.max(largestFailure,Number(1000n*actual.n/actual.d));general++;
}
for(const p of [3,5])for(let s=1;s<=13;s++)check(Array.from({length:p},(_,x)=>Array.from({length:p},(_,v)=>BigInt((7*s+3*x*x+x*v*5+s*v*v+1)%4))));
for(const p of [3,5,7])for(let s=1;s<=4;s++){const large=1n<<60n;check(Array.from({length:p},(_,x)=>Array.from({length:p},(_,v)=>v===(s*x+1)%p?large*BigInt(100+(x*s%7)):v===(x*x+s)%p?1n:0n)))}
console.log(JSON.stringify({exactTwoDimensionalMarkedConvolutions:general,regimeSatisfyingBothThresholds:both,verifiedGlobalAffineConclusions:glob,genuinelyNonuniformPhysicalMarginals:nonuniform,largestUniformDerivativeCollisionFailurePerThousand:largestFailure,witness},null,2));
