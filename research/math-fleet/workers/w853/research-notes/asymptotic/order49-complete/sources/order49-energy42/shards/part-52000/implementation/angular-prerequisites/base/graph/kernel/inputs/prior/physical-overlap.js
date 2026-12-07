"use strict";
const unit=1000000n,nominal=1000000000n,F=1000001n,G=1000000n;
const ceil=(a,b)=>(a+b-1n)/b;
function create(n,calibrate){
 const w=calibrate.profile(n),C=calibrate.certifyScale(w),N=BigInt(n),den=N*N*nominal**2n,upper=[],lower=[];
 for(let i=0;i<n;i++){upper[i]=[];lower[i]=[];for(let k=0;k<n;k++){upper[i][k]=Number(ceil(unit*w[i]*w[k]*F*F,den*G*G));lower[i][k]=w[i]*w[k]*BigInt(Math.abs(i-k))*G*G;}}
 const memo=new Map();
 function bestLoss(coeff,energy,r){const mx=Math.max(...coeff);
  function variance(lam){return coeff.slice(1).reduce((z,c)=>z+Math.max(lam,c-lam)**2,0);}
  let left=0,right=mx;while(right-left>2){const j=(left+right)>>1;if(variance(j)<=variance(j+1))right=j+1;else left=j;}
  let best=Infinity,lam=left;for(let k=left;k<=right;k++)if(variance(k)<variance(lam))lam=k;
  const m0=Math.sqrt(variance(lam)/Math.max(1,energy))/2;
  function maximum(b,m,R){if(b<=0||R===0)return 0;const v=Math.min(R,Math.max(0,Math.floor(b/(2*m))));return Math.max(v*(b-m*v),v===R?0:(v+1)*(b-m*(v+1)));}
  for(const factor of [.45,.7,.9,1,1.2,1.55])for(const lf of [.72,.9,1,1.12,1.32]){
   const mu=Math.max(1,Math.round(m0*factor)),lambda=Math.round(lam*lf);let cost=mu*energy;
   for(let d=1;d<n;d++)cost+=Math.max(maximum(coeff[d]-lambda,mu,Math.min(d-1,r)),maximum(lambda,mu,Math.min(n-1-d,r)));
   if(!Number.isSafeInteger(cost)||cost<0)throw Error('integer dual total');best=Math.min(best,cost);
  }return best;
 }
 function atEnergy(L){
  if(!Number.isSafeInteger(L)||L<0||L>n**3)throw Error('energy budget');if(memo.has(L))return memo.get(L);
  let r=0;while((r+1)*(r+2)<=L)r++;let min=1000000,max=0,where=[];
  for(let i=0;i<n;i++)for(let k=0;k<n;k++)if(i!==k){const v=Number(ceil(nominal*w[i]*w[k]*F**2n*BigInt(Math.min(n-1,Math.abs(i-k)+r)),N*nominal**2n*G**2n));max=Math.max(max,v);}
  for(let i=0;i<n;i++)for(let j=i;j<n;j++){
   if(i+j>=n)continue;const cost=Array(n).fill(0);let sum=0n;
   for(let k=0;k<n;k++){if(k===i||k===j)continue;const a=Math.abs(i-k),b=Math.abs(j-k);sum+=lower[i][k]<lower[j][k]?lower[i][k]:lower[j][k];
    const iAlways=w[i]*F*F*BigInt(Math.min(n-1,a+r))<=w[j]*G*G*BigInt(Math.max(1,b-r)),jAlways=w[j]*F*F*BigInt(Math.min(n-1,b+r))<=w[i]*G*G*BigInt(Math.max(1,a-r));
    if(iAlways)cost[a]+=upper[i][k];else if(jAlways)cost[b]+=upper[j][k];else {cost[a]+=upper[i][k];cost[b]+=upper[j][k];}
   }
   const natural=Number(sum*unit/(den*F*F)),loss=bestLoss(cost,L,r),value=Math.max(0,natural-loss);if(value<min){min=value;where=[i,j,natural,loss];}
  }
  const row={n,L,r,minimumRawOverlap:String(1000*min),maximumRawEntry:String(max),where};memo.set(L,row);return row;
 }return {atEnergy,scale:C};
}
module.exports={create};
