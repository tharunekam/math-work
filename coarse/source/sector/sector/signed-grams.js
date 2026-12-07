'use strict';
function scales(n) {
 let u=Array(n).fill(2);
 for(let j=0;j<90;j++) u=u.map((v,i)=>Math.sqrt(n*n*v/u.reduce((s,w,j)=>s+Math.abs(i-j)*w,0)));
 return u.map((v,i)=>BigInt(Math.round(5e8*(v+u[n-1-i]))));
}
// Test positive definiteness of a symmetric integer matrix. Only the upper triangle is used.
function positiveDefinite(A){
 let previous=1n;const dets=[];
 for(let k=0;k<A.length;k++){
  const pivot=A[k][k];if(pivot<=0n)throw Error('nonpositive leading principal minor at '+k);
  dets.push(pivot.toString().length);
  for(let i=k+1;i<A.length;i++)for(let j=i;j<A.length;j++){
   const z=A[i][j]*pivot-A[k][i]*A[k][j],q=z/previous;
   if(q*previous!==z)throw Error('inexact Bareiss step');A[i][j]=q;
  }
  previous=pivot;
 }
 return dets;
}
function verify(n,certifyScale) {
 const a=scales(n),N=BigInt(n),S=10n**9n,m=n-1,cert=certifyScale(a);
 const W=Array(m).fill(0n),C=Array.from({length:m},()=>Array(m).fill(0n));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  const d=Math.abs(i-j),e=Math.abs(n-1-i-j);if(d===0)continue;
  const w=(a[i]*a[j])**2n;W[d-1]+=w;if(e!==0)C[d-1][e-1]+=w;
 }
 if(a.some((v,i)=>v!==a[n-1-i])||C.some((r,i)=>r.some((x,j)=>x!==C[j][i])))throw Error('reversal symmetry');
 const lines=[[1,0,65,200],[1,0,37,1000],[1,250,1,200],[1,0,194,0],[1,250,111,0],[1,500,50,0],[1,750,11,0],[1,901,0,0],[-1,0,485,0],[-1,250,343,0],[-1,500,211,0],[-1,750,90,0]];
 const out=[];
 for(const [sign,alpha,beta,gamma=0] of lines) {
  const G=W.map((w,i)=>W.map((_,j)=>(i===j?BigInt(alpha)*w+BigInt(beta)*N*N*S**4n:0n)-1000n*BigInt(sign)*C[i][j]+BigInt(gamma)*N*N*S**4n*BigInt((i+1)*(j+1))/10000n));
  const k=m-1;
  const B=G.slice(0,k).map((r,i)=>r.slice(0,k).map((x,j)=>x-r[k]-G[k][j]+G[k][k]));
  const digits=positiveDefinite(B);
  out.push({sign,nominalSlopeThousandths:alpha,offsetThousandths:beta,energyRankCoefficientTenMillionths:gamma,positiveLeadingMinors:digits.length,lastMinorDigits:digits.at(-1)});
 }
 // If every true scale lies between a/F and F*a, a product of four scales
 // differs by relative factor at most F^4-1. Round the induced slope loss outward.
 const U=1000000n,F=1000001n,D=F**4n-U**4n;
 for(const [,a] of lines){
  if((BigInt(a)*D*U**4n+1000n*D*F**4n)*100000n>1000n*U**8n)throw Error('1e-5 scale rounding');
 }
 return {n,units:'v=n²||E||F²/L',scale:cert,extraSlope:'1/100000',lines:out};
}
module.exports={scales,verify};
