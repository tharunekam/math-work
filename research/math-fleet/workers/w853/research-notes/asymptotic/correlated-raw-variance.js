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

function lowerPanel(n,qlo,qhi,vl,vh,sigma,record){
 const N=BigInt(n),Z=1000000n,eu=100000000000n,ares=1000000000n,F=1000001n,G=1000000n,w=approximate(n);if(record.order!==n||record.units!=="100000000000")throw Error("record domain");
 const ceildiv=(a,b)=>a<0n?a/b:(a+b-1n)/b,floor=(a,b)=>-ceildiv(-a,b),root=(a,b)=>{let lo=0n,hi=Z;while(hi*hi*b<a*Z*Z)hi*=2n;while(hi-lo>1n){const m=(lo+hi)/2n;if(m*m*b<a*Z*Z)lo=m;else hi=m;}return hi;};
 const ss=BigInt(sigma),sr=root(ss,Z),f=Array(n).fill(0n),w2=Array(n).fill(0n),bl=f.slice(),bh=f.slice();
 for(let d=1;d<n;d++){let a=0n,h=0n;for(let i=0;i+d<n;i++){const v=w[i]*w[i+d];a+=v;h+=v*v;}bl[d]=floor(a*Z*G**2n,ares**2n*F**2n);bh[d]=ceildiv(a*Z*F**2n,ares**2n*G**2n);
  w2[d]=ceildiv(2n*Z*h*F**4n,ares**4n*G**4n*N*N);}
 for(let d=n-2;d>=1;d--){const[m,g,o]=record.lagRows[d-1].map(BigInt);f[d]=f[d+1]+bl[d]-bh[d+1]+floor(m*Z-2n*sr*g-ss*o,2n*eu);}
 const tDev=BigInt(Math.max(1000000-vl,vh-1000000)),vabs=BigInt(vh);
 const small=ceildiv((2n*Z+tDev)*root(391n*ss,1000n*Z*N),Z)+ceildiv(ss,N);
 const loSqr=root(BigInt(qlo),100000n)-1n,margin=ceildiv(small*Z,loSqr),dmax=Math.floor(n*Math.sqrt(qhi/100000))+2;
 if(100000n*BigInt(dmax)**2n<N*N*BigInt(qhi))throw Error("domain radius");
 const zlo=[0,1,2,3,4,5,6,7,8,10,12,15,18,21,24,27,30,33,36,39,42,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,90,95,100,120,150,200];
 const rawGeometry=require("./natural-schatten-tangents").one(n,1);
 if(rawGeometry.n!==n||rawGeometry.unit!==10000000000000)throw Error("raw mixed lag units");
 const mixedGram=BigInt(rawGeometry.powers[1][5]),maxVariance=w2.reduce((a,b)=>a>b?a:b),Rmax=root(maxVariance,Z),ds=root(391n*ss*100000n,1000n*Z*N*BigInt(qlo)),shift=ceildiv(ss*Z,N*loSqr);
 const center=ceildiv((2n*Z+tDev)**2n*ds**2n,Z**3n)+ceildiv(2n*sr*mixedGram,BigInt(rawGeometry.unit)),Cex=ceildiv(4n*tDev*(2n*Z+tDev),Z)+ceildiv(2n*vabs*vabs*tDev,Z*Z),cross=ceildiv(Cex*Rmax*ds,Z*Z);
 const lower=zlo.map((z,j)=>{if(!j)return 0n;const x=root(BigInt(zlo[j-1]),100n)-1n,v=x-margin;const old=v<=0n?0n:floor(v*v*Z**3n,vabs**4n),w=x>shift?x-shift:0n;const fresh=floor((floor(w*w,Z)-center-cross)*Z**4n,vabs**4n);return fresh>old?fresh:old;}),best=zlo.map(()=>-10000000000n),en=N*N*BigInt(qlo);
 for(const t of [0,250,500,750,1000,1500,2000,2500,3000,4000,5000,6500,8000]){
  for(const l of [800,900,1000,1100,1170,1230,1280,1320,1360,1400,1430,1460,1500,1550,1600,1650,1700,1800,1900,2000,2200,2400,2600]){
   const vals=Array.from({length:n},(_,d)=>Float64Array.from({length:n},(_,k)=>{if(!d||!k||Math.abs(k-d)>dmax)return-1e14;
    return safe(-2n*f[d]*BigInt(k-d)+(BigInt(l*1000)+ceildiv(BigInt(t)*w2[d],1000n))*BigInt((k-d)**2));}));
   const {psi}=prices(vals);let sup=0n;for(let d=1;d<n;d++){let m=-Infinity;for(let k=Math.max(1,d-dmax);k<=Math.min(n-1,d+dmax);k++)m=Math.max(m,vals[d][k]-psi[k]);if(!Number.isSafeInteger(m)||!Number.isSafeInteger(psi[d]))throw Error("integer dual");sup+=BigInt(m)+BigInt(psi[d]);}if(sup<0n)throw Error("identity pricing");
   for(let j=0;j<best.length;j++){const b=BigInt(l*1000)+floor(BigInt(t)*lower[j],1000n)-ceildiv(100000n*sup,en);if(b>best[j])best[j]=b;}
  }}
 for(let j=1;j<best.length;j++)if(lower[j]>maxVariance)best[j]=100000000n;return {order:n,low:qlo,high:qhi,vmin:vl,vmax:vh,square:sigma,unit:1000000,caps:zlo,net:best.map(Number),rawVarianceFloor:lower.map(Number)};
}
module.exports={lowerPanel};