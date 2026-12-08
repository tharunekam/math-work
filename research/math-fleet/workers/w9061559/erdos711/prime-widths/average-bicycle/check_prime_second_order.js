"use strict";
// Exact finite audit, not Lean or analytic theorem verification.
function audit(){
 let counts={boxes:0,sitePrimeChecks:0,phaseAssignments:0,mixtures:0,coefficientChecks:0,positiveCollisions:0,failures:0};
 const prime=n=>n>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(d=>n%d!==0);
 function chooseDP(P,h){let dp=[1n];for(const p of P){let a=Array(dp.length+1).fill(0n);for(let j=0;j<dp.length;j++){a[j]+=dp[j]*BigInt(p-h);a[j+1]+=dp[j]*BigInt(h)}dp=a}return dp}
 function check(n,H,P,exhaustive){const u=Math.floor(H/4),lo=n-H+u,hi=n-u,h=hi-lo,L=2*n-H; if(!h)return;
   for(const p of P)for(let x=lo;x<hi;x++){if(!(x>=0&&x<p&&x+p>=L))throw Error("singleton");counts.sitePrimeChecks++}
   const dp=chooseDP(P,h),den=P.reduce((a,p)=>a*BigInt(p),1n); if(dp.reduce((a,b)=>a+b,0n)!==den)throw Error("mass");
   const hB=BigInt(h);let fall=1n,good=0n;
   for(let m=0;m<=P.length;m++){if(m>0)fall*=BigInt(Math.max(0,h-m+1));const div=hB**BigInt(m);let num=dp[m]*fall;if(num%div!==0n)throw Error("integer count");good+=num/div;counts.coefficientChecks++}
   if(good<0n||good>den)throw Error("range");if(good<den)counts.positiveCollisions++;
   if(exhaustive){let c=0n,all=0n;function rec(i,seen,bad){if(i===P.length){all++;if(!bad)c++;return}for(let x=0;x<P[i];x++){const active=x>=lo&&x<hi;const collision=active&&seen.has(x);if(active&&!collision)seen.add(x);rec(i+1,seen,bad||collision);if(active&&!collision)seen.delete(x)}} rec(0,new Set(),false);if(c!==good||all!==den)throw Error("enumeration");counts.phaseAssignments+=Number(all);counts.mixtures++}
   counts.boxes++;
 }
 for(let n=4;n<=400;n++)for(let H=1;H<=Math.floor(n/2);H++){const u=Math.floor(H/4),P=[];for(let p=n-u;p<=n;p++)if(prime(p))P.push(p);check(n,H,P,P.reduce((a,p)=>a*p,1)<=2000)}
 // Independently uniform synthetic labels include dense nonprime boxes and
 // provide positive collision controls without treating composite CRT as independent.
 for(let n=4;n<=40;n++)for(let H=4;H<=Math.floor(n/2);H++){const u=Math.floor(H/4),P=Array.from({length:Math.min(4,u+1)},(_,i)=>n-u+i);check(n,H,P,P.reduce((a,p)=>a*p,1)<=50000)}
 if(counts.positiveCollisions===0)throw Error("missing positive controls");return counts;
}
console.log(JSON.stringify(audit(),null,2));
