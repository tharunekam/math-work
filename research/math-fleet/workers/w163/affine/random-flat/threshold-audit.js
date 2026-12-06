'use strict';
function auditThreshold(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const pow2=d=>1n<<BigInt(d);
 const D=d=>((pow2(d)-1n)*(pow2(d)-2n))/6n-pow2(d)+1n+BigInt(d);
 const G=d=>((pow2(d)-1n)*(pow2(d)-2n))/2n;
 const gc=(m,d)=>{if(d<0||d>m)return 0n;let a=1n,b=1n;for(let i=0;i<d;i++){a*=pow2(m-i)-1n;b*=pow2(d-i)-1n;}return a/b;};
 let rankSteps=0,ratioChecks=0,gaussianChecks=0,overlapChecks=0,distributionChecks=0,packingChecks=0,edgeChecks=0,flatChecks=0;
 for(let d=0;d<=40;d++){assert(D(d+1)-D(d)===G(d),'rank step');rankSteps++;for(let h=1;h<=d;h++){assert(D(h)*BigInt(d)<=D(d)*BigInt(h),'rank average');ratioChecks++;}}
 for(let m=1;m<=40;m++)for(let d=0;d<=m;d++){
   const c=gc(m,d),v=pow2(d*(m-d));assert(v<=c&&c<=4n*v,'Gaussian bounds');gaussianChecks++;
   let sum=0n;
   for(let h=0;h<=d;h++){
     if(d-h>m-d)continue;
     const n=gc(d,h)*gc(m-d,d-h)*pow2((d-h)*(d-h));sum+=n;
     if(h){let e=h*(m-2*d+h);assert(e>=0&&n*pow2(e)<=16n*c,'overlap bound');overlapChecks++;}
   }assert(sum===c,'overlap distribution');distributionChecks++;
 }
 let seed=123456;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(let m=1;m<=6;m++){
 const N=2**m, max=m<=3?2**N-1:1000;
 for(let i=1;i<=max;i++){
   const A=Array.from({length:N},(_,x)=>x).filter(x=>m<=3?((i>>x)&1):rng()%7<3);
   if(!A.length)continue;
   const S=[...new Set(A.flatMap(x=>A.map(y=>x^y)))],SS=new Set(S.flatMap(x=>S.map(y=>x^y)));
   const used=new Set();let shifts=0;
   for(let s=0;s<N;s++)if(S.every(x=>!used.has(x^s))){shifts++;for(const x of S)used.add(x^s);}
   assert(shifts*SS.size>=N&&SS.size<=S.length*S.length,'greedy shifts');packingChecks++;
   const E=new Set();
   for(const z of A)for(let u=0;u<A.length;u++)for(let v=u+1;v<A.length;v++){const x=A[u]^z,y=A[v]^z;E.add(Math.min(x,y)*N+Math.max(x,y));}
   const a=A.length,q=S.length,r=E.size-q+1;assert(r>=0&&r<=(q-1)*(q-2)/2,'image rank cap');assert(E.size<=(a-1)*a*(a-1)/2,'center repetition cap');edgeChecks++;
   if(q===a){assert(E.size===a*(a-1)/2&&shifts*a===N,'affine flat exact');flatChecks++;}
 }
 }
 return {rankSteps,ratioChecks,gaussianChecks,overlapChecks,distributionChecks,packingChecks,edgeChecks,flatChecks};
}
console.log(JSON.stringify(auditThreshold(),null,2));
