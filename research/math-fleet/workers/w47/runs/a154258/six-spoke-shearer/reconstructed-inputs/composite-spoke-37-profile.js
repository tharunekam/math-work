"use strict";
const {certifySeparation}=require("./composite-difference-discriminant.js");
function differenceData(N,core,mode,q){const T=2*mode*core*q,b=T/q,F=[0n,1n];for(let i=2;i<=T+1;i++)F.push((F[i-1]+F[i-2])%N);if(F[T]!==0n||F[T+1]!==1n)throw Error("composite Fibonacci state");const W=F.slice(0,T).map(x=>x*x%N),A=new Set(),B=new Set();
for(let a=0;a<b;a++){const ord=a%2===0&&(mode===1||a%3!==0);
 for(let j=0;j<q;j++)for(let k=0;k<j;k++){const i=a+j*b,l=a+k*b;for(const [arr,set] of [[W,B],...(ord?[[F,A]]:[])]){let d=(arr[i]-arr[l]+N)%N;if(!d)continue;if(d>N-d)d=N-d;set.add(d);}}}
return {A:[...A],B:[...B],F,W,T,b};}
function residualFiberProfile(n,data,core,mode,q){
 const F=data.F,W=data.W,b=data.b, best=Array.from({length:2},()=>Array(6).fill(0)),examples=best.map(v=>v.map(()=>null));
 const hats=Array.from({length:b},(_,i)=>Array.from({length:q},(_,j)=>i+b*j));let cells=0,checked=0;
 for(let a=0;a<b;a+=2){if(mode===3&&a%3===0)continue;
  for(let t=0;t<b;t++){const freq=new Map();let high=0,at=0n;
   for(const i of hats[a])for(const j of hats[t]){let z=F[i]+W[j];if(z>=n)z-=n;const k=(freq.get(z)||0)+1;freq.set(z,k);if(k>high){high=k;at=z;}}
   if(high>q)throw Error("ordinary injection");cells++;checked+=q*q;
   for(let h=0;h<2;h++)if((a-2-2*h)%(mode===1?2:6)===0)for(let j=0;j<6;j++)if((t-j)%(mode===1?2:6)===0&&high>best[h][j]){best[h][j]=high;examples[h][j]=[a,t,String(at)];}
  }
 }
 for(let h=0;h<2;h++)for(let j=0;j<6;j++){const [a,t,r]=examples[h][j];let found=0;for(const idx of hats[t])for(const k of hats[a])if((W[idx]+F[k])%n===BigInt(r))found++;if(found!==best[h][j])throw Error("witness");}
 return {phase_maxima:best,witnesses:examples,coset_pairs:cells,ordered_pairs:checked};
}
function analyzeResidual(N,core,mode,q){
 if(N===1n)return [];
 const visited=new Map(),jobs=[N],splits=[],leaves=[];while(jobs.length){const n=jobs.pop();if(visited.has(n.toString()))continue;visited.set(n.toString(),true);
  const data=differenceData(n,core,mode,q),cert=certifySeparation(n,data);
  if(cert.factor){const f=cert.factor;if(f<=1n||f>=n||n%f)throw Error("invalid split");splits.push({parent:String(n),divisor:String(f),method:cert.method,positions:cert.positions??null});jobs.push(f,n/f);continue;}
  leaves.push({modulus:String(n),certificate:cert,profile:residualFiberProfile(n,data,core,mode,q)});
 }
 return {initial:String(N),core,mode,q,splits,leaves};
}
module.exports={analyzeResidual,differenceData};
