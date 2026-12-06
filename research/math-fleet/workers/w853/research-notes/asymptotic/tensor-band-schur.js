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


function verify(first,last){
 const S=1000000000n,W=1000000000000n,E=1000001n,Z=1000000n,rows=[];
 for(let n=first;n<=last;n++){
  const a=approximate(n),N=BigInt(n),prod=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>a[i]*a[j]));
  // Unnormalized positive operator for the full Fourier mode set, including twice the zero mode.
  function apply(w){
   const minus=Array(2*n-1).fill(0n),plus=Array(2*n-1).fill(0n);
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){const y=prod[i][j]*w[i][j];minus[i-j+n-1]+=y;plus[i+j]+=y;}
   return w.map((r,i)=>r.map((_,j)=>prod[i][j]*(minus[i-j+n-1]+plus[i+j])));
  }
  let w=Array.from({length:n},()=>Array(n).fill(W));
  for(let t=0;t<22;t++){
   const v=apply(w),top=[0n,0n];for(let i=0;i<n;i++)for(let j=0;j<n;j++){const s=(i+j)%2;if(v[i][j]>top[s])top[s]=v[i][j];}
   w=v.map((r,i)=>r.map((z,j)=>1n+z*W/top[(i+j)%2]));
  }
  const v=apply(w),base=N*S**4n*Z**4n,coef=1000000n*E**4n;let paired=0n,full=0n;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const den=base*w[i][j],y=v[i][j],d=2n*prod[i][j]**2n*w[i][j];
   const c=(coef*y+den-1n)/den,m=(coef*(y-d)+den-1n)/den;
   if(c>full)full=c;if(m>paired)paired=m;
  }
  rows.push({order:n,signedMillionths:Number(paired),fullMillionths:Number(full)});
 }
 return {orders:[first,last],signedUpper:Math.max(...rows.map(v=>v.signedMillionths)),fullUpper:Math.max(...rows.map(v=>v.fullMillionths)),unit:1000000,rows};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));
