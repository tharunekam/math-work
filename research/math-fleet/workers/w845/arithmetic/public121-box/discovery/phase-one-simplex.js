"use strict";
// Bounded-variable phase-I simplex. Every rejection has an exact integer
// separating covector checked below. A numerical failure remains undecided.
function simplex(S,D,limit=3000){
 const m=S.eq.length,free=[],rhs0=Int32Array.from(S.eq,e=>e.b);
 for(let j=0;j<S.d;j++)if(D[j]<0)free.push(j);else if(D[j])for(const [i,w] of S.cols[j])rhs0[i]-=w;
 const n=free.length,cols=free.map(j=>S.cols[j].map(([i,w])=>[i,rhs0[i]<0?-w:w]));
 const rhs=Float64Array.from(rhs0,Math.abs),inv=Array.from({length:m},(_,i)=>{const a=new Float64Array(m);a[i]=1;return a;});
 const basis=Int32Array.from({length:m},(_,i)=>n+i),state=new Int8Array(n+m);for(let i=0;i<m;i++){cols.push([[i,1]]);state[n+i]=1;}
 const xb=rhs.slice(),y=new Float64Array(m),w=new Float64Array(m),x=new Float64Array(S.d);let flips=0,degenerate=0;
 function construct(){
  for(let j=0;j<S.d;j++)x[j]=D[j]>=0?D[j]:0;for(let j=0;j<n;j++)if(state[j]===2)x[free[j]]=1;
  for(let i=0;i<m;i++)if(basis[i]<n)x[free[basis[i]]]=Math.max(0,Math.min(1,xb[i]));
 }
 function check(){
  const max=Math.max(...y.map(Math.abs));if(!max)return null;
  for(const scale of [100000,10000000,1000000000]){
   const v=Array.from(y,(t,i)=>Math.round(scale*t*(rhs0[i]<0?-1:1)/max)),vB=v.map(BigInt);
   let left=0n,bound=0n;for(let i=0;i<m;i++)left+=vB[i]*BigInt(rhs0[i]);
   for(const j of free){let sum=0n;for(const [i,w] of S.cols[j])sum+=vB[i]*BigInt(w);if(sum>0n)bound+=sum;}
   if(left>bound)return {y:v,left:String(left),bound:String(bound)};
  }return null;
 }
 for(let iter=0;iter<limit;iter++){
  y.fill(0);for(let i=0;i<m;i++)if(basis[i]>=n)for(let h=0;h<m;h++)y[h]+=inv[i][h];
  let enter=-1,sgn=0,score=0;const bland=degenerate>2*m;
  for(let j=0;j<n+m;j++){if(state[j]===1)continue;let cost=j<n?0:1;for(const [i,w] of cols[j])cost-=y[i]*w;
   const direction=state[j]===2?-1:1,gain=-cost*direction;if(gain>1e-8&&(bland||gain>score)){enter=j;sgn=direction;score=gain;if(bland)break;}
  }
  if(enter<0){let obj=0;for(let i=0;i<m;i++)if(basis[i]>=n)obj+=xb[i];construct();const cert=obj>1e-7?check():null;
   return {status:cert?'excluded':obj<1e-7?'feasible':'unknown',iter,flips,objective:obj,certificate:cert,x};}
  for(let i=0;i<m;i++){let t=0;for(const [h,a] of cols[enter])t+=inv[i][h]*a;w[i]=t;}
  let theta=enter<n?1:Infinity,pivot=-1;
  for(let i=0;i<m;i++){
   const d=sgn*w[i];let t=Infinity;if(d>1e-9)t=Math.max(0,xb[i])/d;else if(d< -1e-9&&basis[i]<n)t=Math.max(0,1-xb[i])/-d;
   if(Number.isFinite(t)&&(t<theta-1e-9||(Math.abs(t-theta)<=1e-9&&(pivot<0||basis[i]<basis[pivot])))){theta=t;pivot=i;}
  }
  if(!Number.isFinite(theta)){construct();return {status:'unknown',iter,flips,x};}
  for(let i=0;i<m;i++)xb[i]-=theta*sgn*w[i];degenerate=theta<1e-8?degenerate+1:0;
  if(pivot<0){state[enter]=state[enter]===2?0:2;flips++;continue;}
  const leave=basis[pivot];state[leave]=sgn*w[pivot]>0?0:2;
  xb[pivot]=(sgn===1?0:1)+sgn*theta;basis[pivot]=enter;state[enter]=1;
  const mul=w[pivot];for(let h=0;h<m;h++)inv[pivot][h]/=mul;
  for(let i=0;i<m;i++)if(i!==pivot&&w[i])for(let h=0;h<m;h++)inv[i][h]-=w[i]*inv[pivot][h];
 }
 construct();return {status:'unknown',iter:limit,flips,x};
}
module.exports={simplex};