"use strict";
// Finite arithmetic replay, Node 18+. Analytic bounds are proved in the manuscript.
function ok(b){if(!b)throw Error("check failed")}
const N=50000,spf=new Int32Array(N+1),phi=new Int32Array(N+1);
for(let i=0;i<=N;i++)phi[i]=i;
for(let p=2;p<=N;p++)if(!spf[p]){
  for(let n=p;n<=N;n+=p){if(!spf[n])spf[n]=p;phi[n]-=phi[n]/p}
}
const v2=n=>{let k=0;while(n%2===0){n/=2;k++}return k};
const records=[];let residueChecks=0,fermatFactors=0,rankControls=0;
for(let m=1;m<=N;m++){
 let n=m,last=0,squarefree=true;const ps=[];
 while(n>1){const p=spf[n];if(p===last){squarefree=false;break}ps.push(p);last=p;n/=p}
 if(!squarefree)continue;
 const f=phi[m],k=v2(f),d=f/(2**k);
 const powers=ps.filter(p=>p%2).map(p=>{const j=v2(p-1),v=(p-1)/2**j;if(v===1){ok((j&(j-1))===0);fermatFactors++}return {p,j,v}});
 ok(powers.reduce((v,u)=>v*u.v,1)===d);
 ok(k>=ps.length-1);
 for(let z=1;z<=10;z++){
   const q=2**z;
   let prod=m%2===0?2:1;
   for(const u of powers)if(u.j<z)prod=prod*u.p%q;else ok(u.p%q===1);
   ok(m%q===prod%q);residueChecks++;
 }
 for(const [a,b] of [[1,2],[2,3],[3,4],[4,7],[31,83]]){
   const D=b*f-a*m;if(D<=0)continue;
   // Nielsen: 2^rank log(a+1) >= log(1+xT). Use exact integer powers.
   const rhs=(BigInt(a)+1n)**(2n**BigInt(ps.length));
   ok(BigInt(D)*rhs>=BigInt(D+a*m));rankControls++;
 }
 records.push({m,f,k,d,rank:ps.length});
}
records.sort((u,v)=>u.f*v.m-v.f*u.m);
let identities=0,distinctRequired=0,oneSidedObstructions=0,largestDepth=0;
for(let i=1;i<records.length;i++){
 const old=records[i-1],cur=records[i];
 ok(old.f*cur.m!==cur.f*old.m);
 let [u,v]=old.k<=cur.k?[old,cur]:[cur,old];const h=v.k-u.k,r=2n**BigInt(h);
 // Rational test centre a/b lies just below the smaller of the two exact ratios.
 const b=8n*BigInt(old.m)*BigInt(cur.m),a=8n*BigInt(old.f)*BigInt(cur.m)-1n;
 const d1=BigInt(u.d),d2=BigInt(v.d),m1=BigInt(u.m),m2=BigInt(v.m);
 const e1=b*BigInt(u.f)-a*m1,e2=b*BigInt(v.f)-a*m2;
 const U=r*d2*e1,V=d1*e2,z=d1*m2-r*d2*m1;
 ok(e1>0n&&e2>0n);ok(a*z===U-V);identities++;
 if(z!==0n){ok(U>=a||V>=a);distinctRequired++}
 if((U<a)!==(V<a))oneSidedObstructions++;
 largestDepth=Math.max(largestDepth,h);
}
console.log(JSON.stringify({squarefreeLabels:records.length,residueChecks,fermatFactors,rankControls,exactCrossIdentities:identities,distinctRequired,oneSidedObstructions,largestExponentDifference:largestDepth,result:"pass"}));
