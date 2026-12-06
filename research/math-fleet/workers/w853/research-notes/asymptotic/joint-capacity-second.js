"use strict";
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}




const unit=1000n,U=1000000000n,c=1000001n,g=1000000n,A=1024n;
function ceil(x,y){return (x+y-1n)/y;}
function safe(x){const y=Number(x);if(!Number.isSafeInteger(y))throw Error("integer magnitude");return y;}
function quadBudget(n,z){return Math.floor(Math.sqrt(z/1000)*n)+2;}
// Find exact assignment prices. The final upper bound is subsequently obtained directly
// from those prices, so the proof does not require the optimization routine.
function prices(cost){
 const N=cost.length-1,uc=new Float64Array(N+1),vc=new Float64Array(N+1),p=new Int32Array(N+1),way=new Int32Array(N+1);
 for(let i=1;i<=N;i++){
  p[0]=i;let col=0;const mv=new Float64Array(N+1).fill(Infinity),used=new Uint8Array(N+1);
  do{used[col]=1;const h=p[col],row=cost[h];let d=Infinity,b=0;
   for(let j=1;j<=N;j++)if(!used[j]){const t=-row[j]-uc[h]-vc[j];if(t<mv[j]){mv[j]=t;way[j]=col;}if(mv[j]<d){d=mv[j];b=j;}}
   for(let j=0;j<=N;j++)if(used[j]){uc[p[j]]+=d;vc[j]-=d;}else mv[j]-=d;col=b;
  }while(p[col]);
  do{const h=way[col];p[col]=p[h];col=h;}while(col);
 }
 return {psi:Array.from(vc,k=>-k),p};
}


function pricesForVariance(n,qlo,qhi,breaks=[0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,70]){
 const N=BigInt(n),Z=1000000n,U=1000000000n,F=1000001n,G=1000000n,w=approximate(n),up=(a,b)=>a<0n?a/b:(a+b-1n)/b,fl=(a,b)=>-up(-a,b);
 const l=Array(n).fill(0n),h=l.slice(),w2=l.slice(),w3=l.slice(),a=l.slice();for(let d=1;d<n;d++){let v=0n,z=0n;for(let i=0;i+d<n;i++){const k=w[i]*w[i+d];v+=k;z+=k*k;}l[d]=fl(v*Z*G**2n,U**2n*F**2n);h[d]=up(v*Z*F**2n,U**2n*G**2n);w2[d]=fl(2n*Z*z*G**4n,U**4n*F**4n*N*N);w3[d]=up(2n*Z*z*F**4n,U**4n*G**4n*N*N);}
 const ad=require("./natural-adjoint-schatten").one(n,1);if(ad.n!==n||ad.unit!==10000000000000)throw Error("adjoint units");for(let d=1;d<n;d++){const p=ad.lagValues[d];if(p.some(v=>!Number.isSafeInteger(v)))throw Error("adjoint integer");l[d]+=fl(BigInt(p[0])*Z,2n*BigInt(ad.unit));h[d]+=up(BigInt(p[1])*Z,2n*BigInt(ad.unit));}
 for(let d=n-2;d>=1;d--)a[d]=a[d+1]+l[d]-h[d+1];
 const dmax=Math.floor(n*Math.sqrt(qhi/100000))+2;if(100000n*BigInt(dmax)**2n<N*N*BigInt(qhi))throw Error("energy radius");
 const best=breaks.map(()=>-10000000000n);for(const t of [-6000,-4000,-2500,-1500,-1000,-500,0,250,500,750,1000,1500,2000,2500,3000,4000,5000,6500,8000,10000]){
  for(const m of [500,650,800,950,1100,1200,1280,1340,1400,1460,1550,1650,1750,1850,2000,2150,2300,2500,2800,3100,3500,4000,4750,5500]){
   const mat=Array.from({length:n},(_,d)=>Float64Array.from({length:n},(_,k)=>{if(!d||!k||Math.abs(k-d)>dmax)return-1e14;
    const y=BigInt(k-d);return safe(-2n*a[d]*y+(BigInt(m*1000)+up(BigInt(t)*(t>=0?w3[d]:w2[d]),1000n))*y*y);}));
   const {psi}=prices(mat);let sup=0n;for(let d=1;d<n;d++){let v=-Infinity;for(let k=Math.max(1,d-dmax);k<=Math.min(n-1,d+dmax);k++)v=Math.max(v,mat[d][k]-psi[k]);if(!Number.isSafeInteger(v)||!Number.isSafeInteger(psi[d]))throw Error("dual");sup+=BigInt(v)+BigInt(psi[d]);}if(sup<0n)throw Error("identity");
   for(let j=1;j<breaks.length;j++){const b=BigInt(1000*m+t*(t>=0?breaks[j-1]:breaks[j])*10)-up(100000n*sup,N*N*BigInt(qlo));if(b>best[j])best[j]=b;}
  }}
 return {n,qlo,qhi,breaks,maxVariance:Number(w3.reduce((a,b)=>a>b?a:b)),unit:1000000,raw:best.map(Number)};
}
module.exports={pricesForVariance};