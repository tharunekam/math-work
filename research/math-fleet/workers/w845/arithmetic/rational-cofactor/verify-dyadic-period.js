"use strict";
function check(packet){
 const degreeList=packet.degrees, N=Math.max(...degreeList), cap=packet.dyadicCap;
 if(!Number.isInteger(cap)||cap<1||(cap&(cap-1))||new Set(degreeList).size!==degreeList.length||degreeList.some(x=>!Number.isInteger(x)||x<0))throw Error("invalid certificate");
 function counts(omit=0){const z=Array(N+1).fill(0n);z[0]=1n;
  for(let k=1;k<=9;k++)if(k!==omit)for(let j=k;j<=N;j++)z[j]+=z[j-k];return z;}
 const u=counts(),sites=new Uint8Array(N+1);let target=0;for(const n of degreeList){sites[n]=1;if(u[n]%2n)throw Error("nonzero target parity");target^=Number((u[n]>>1n)&1n);}
 if(target!==1)throw Error("zero right hand side");
 for(let j=0;j<45;j++){let a=0;for(const n of degreeList)if(n>=j)a^=Number(u[n-j]&1n);if(a)throw Error("bad transient");}
 const details=[];
 for(let k=1;k<=9;k++){
   const q=counts(k).map(x=>Number(x&1n));let odd=k;while(!(odd%2))odd/=2;
   const d=315*cap/odd,columns=new Uint8Array(d);
   if(packet.freeEven&&k%2===0)continue;
   for(const n of degreeList)for(let j=0;j*k<=n;j++)columns[j%d]^=q[n-k*j];
   if(columns.some(x=>x!==0))throw Error("periodic column at "+k);
   details.push({weight:k,projectedRawPeriodDivides:d,verifiedResidues:d});
 }
 let evenColumns=0;
 if(packet.freeEven){
  for(let t=0;t<=N;t+=2){let z=0;for(const n of degreeList)if(n>=t)z^=Number(u[n-t]&1n);if(z)throw Error("arbitrary even forcing at "+t);evenColumns++;}
 }
 return {dyadicCap:cap,evenRowsArbitrary:packet.freeEven,observations:degreeList.length,through:N,rhs:target,transientColumns:45,verifiedRawRows:details,arbitraryEvenForcingColumns:evenColumns};
}
module.exports={check};