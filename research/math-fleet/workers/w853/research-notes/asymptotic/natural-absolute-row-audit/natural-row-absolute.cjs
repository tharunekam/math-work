"use strict";
const fs=require("node:fs");
const U=1000000000n,Q=10000, V=1000000000000n;
const ceil=(x,y)=>(x+y-1n)/y;
function approx(n){
 let x=new Float64Array(n).fill(2);for(let p=0;p<72;p++){
 let total=0,sum=0,left=0;for(let i=0;i<n;i++){total+=x[i];sum+=i*x[i];}
 const next=new Float64Array(n);for(let i=0;i<n;i++){next[i]=Math.sqrt(n*n*x[i]/sum);left+=x[i];sum+=2*left-total;}x=next;
 }
 return Array.from(x,(v,i)=>BigInt(Math.round(5e8*(v+x[n-1-i]))));
}
function absoluteGrid(a,Q){
 const n=a.length,den=n*Q*Q,peak=Math.max(...a);
 // bound the sum of absolute integer numerators and every multiplication.
 if(!Number.isSafeInteger(256*Math.max(den,peak*peak*n)))throw Error("grid integer bound");let top=0n,at=0;
 for(let i=0;i<n;i++){let sum=0n;for(let b=0;b<n;b+=256){let chunk=0;for(let j=b;j<Math.min(n,b+256);j++)chunk+=Math.abs(den-a[i]*a[j]*Math.abs(i-j));sum+=BigInt(chunk);}if(sum>top){top=sum;at=i;}}
 return {upper:ceil(V*BigInt(top),BigInt(den)*BigInt(n)),at};
}
function verify(profile){
 let worst=0n,where=0;const fac=1000001n,W=1000000n;
 for(let n=21;n<1000;n++){
  const N=BigInt(n),b=approx(n),den=N*N*U*U,total=b.reduce((a,c)=>a+c,0n);let s=b.reduce((a,c,j)=>a+BigInt(j)*c,0n),left=0n;
  for(let i=0;i<n;i++){
   if(b[i]<U||b[i]>2550000000n||b[i]!==b[n-1-i])throw Error("trial "+n);
   const e=b[i]*s-den;if((e<0n?-e:e)*100000000n>den)throw Error("trial residual "+n);
   left+=b[i];s+=2n*left-total;
  }
  // Normalized overlap >=3/25; use exact X=3r_max/(25r_min-22r_max).
  if(25n*(N*N-4n)*100000000n<24n*N*N*100000001n)throw Error("overlap");
  const x=3n*100000001n,y=25n*99999999n-22n*100000001n;
  if(x*100000000n*W*W>y*99999999n*fac*fac||x*100000001n*W*W>y*100000000n*fac*fac)throw Error("scale enclosure");
  const q=b.map(v=>Number((v+50000n)/100000n)),g=absoluteGrid(q,Q);
  const extra=ceil(V*(fac*fac-W*W),W*W)+ceil(V*(2n*25501n+1n),2n*10000n**2n);
  const v=g.upper+extra;if(v>worst){worst=v;where=n;}
 }
 const K=profile.cells;if(K!==4096||profile.units!==1000000)throw Error("calibrated knots");
 // Using the exact fine knots would make the accumulated binary64 numerator too large.
 // Round the knots on the smaller grid, then bound each product change from 0.00005 per site.
 const raw=absoluteGrid(profile.values.map(v=>Math.floor((v+50)/100)),Q);
 const rounded=ceil(V*(2n*25501n+1n),2n*10000n**2n);
 const lip=1671n,ld=100n,N=1000n,Kb=BigInt(K);
 const global=raw.upper+rounded+ceil(V*lip,2n*Kb*ld)+ceil(V*182n,8n*Kb*Kb)+ceil(V*182n,8n*N*N)
              +ceil(V*(1000040n**2n-1000000n**2n),1000000n**2n);
 if(worst>=588000000000n||global>=588000000000n)throw Error("row cutoff "+[worst,global]);
 return {finiteOrders:[21,999],finiteUpperTrillionths:String(worst),finiteWorstOrder:where,profileGridUpper:String(raw.upper),profileGridWorstIndex:raw.at,allOrdersFrom:1000,uniformUpperTrillionths:String(global),target:"0.588"};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));