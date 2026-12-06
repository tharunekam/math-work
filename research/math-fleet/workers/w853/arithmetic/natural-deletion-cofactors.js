"use strict";
const {permanent}=require("./path-distance-transfer");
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

function verify(n){
 const scale=1000000000n,units=1000000000n,up=1000001n,down=1000000n,N=BigInt(n),P=permanent(n),A=approximate(n),C=new Map(),lower=[],upper=[];
 let K=0n,delta=0n,site=[],slopeSite=[];
 for(let i=0;i<n;i++){
   let row=0n;lower[i]=[];upper[i]=[];
   for(let j=0;j<n;j++){
     let x=Math.min(i,j),y=Math.max(i,j);
     if(n-1-y<x){const xx=n-1-y;y=n-1-x;x=xx;}
     const k=x*n+y;if(!C.has(k))C.set(k,permanent(n,[x],[y]));
     const c=C.get(k);row+=BigInt(Math.abs(i-j))*c;
     const num=N*N*c*scale*scale*units,den=P*A[i]*A[j],dhi=den*down**2n;
     const l=num*down**2n/(den*up**2n),u=(num*up**2n+dhi-1n)/dhi;
     lower[i][j]=l;upper[i][j]=u;
     const a=(units-l)*N,b=(u-units)*N,h=a>b?a:b;if(h>K){K=h;site=[i,j];}
     if(j){const f=(u-lower[i][j-1])*N*N,g=(upper[i][j-1]-l)*N*N,c=f>g?f:g;if(c>delta){delta=c;slopeSite=[i,j-1];}}
   }
   if(row!==P)throw Error("Laplace expansion at "+n+"/"+i);
 }
 return {n,permanent:String(P),distinctMinorComputations:C.size,scale:String(units),
  scaledDeviationUpper:String(K),scaledAdjacentDifferenceUpper:String(delta),worstSite:site,worstAdjacent:slopeSite};
}
module.exports={verify};
if(require.main===module){const rows=[];for(let n=Number(process.argv[2]);n<=Number(process.argv[3]);n++)rows.push(verify(n));console.log(JSON.stringify(rows,null,2));}
