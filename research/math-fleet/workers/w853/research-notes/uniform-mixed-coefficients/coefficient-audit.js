"use strict";
function fixedFree(n,t){
 const factorial=k=>{let p=1n;for(let i=1;i<=k;i++)p*=BigInt(i);return p;};
 let d=0n,bin=1n;for(let i=0;i<=t;i++){d+=(i%2?-1n:1n)*bin*factorial(n-i);bin=bin*BigInt(t-i)/BigInt(i+1);}return d;
}
function formula(n,a,b){
 const x=Array(n).fill(0n),y=Array(n).fill(0n);let H=0n;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){const d=Math.abs(i-j);x[i]+=BigInt(a[d]);y[i]+=BigInt(b[d]);H+=BigInt(a[d])*BigInt(b[d]);}
 const S=x.reduce((u,v)=>u+v),T=y.reduce((u,v)=>u+v),R=x.reduce((u,v,i)=>u+v*y[i],0n);
 const D=fixedFree(n-2,n-4),E=fixedFree(n-2,n-3),F=fixedFree(n-2,n-2);
 return D*S*T+(2n*E-4n*D)*R+(2n*D-2n*E+F)*H;
}
function direct(n,a,b){
 const count=2**n,z=Array.from({length:count},()=>[0n,0n,0n,0n]);z[0][0]=1n;
 for(let s=0;s<count-1;s++){let i=0;for(let m=s;m;m&=m-1)i++;
  for(let j=0;j<n;j++)if(!(s&(1<<j))&&j!==i){
    const t=z[s|(1<<j)],u=z[s],d=Math.abs(i-j),A=BigInt(a[d]),B=BigInt(b[d]);
    t[0]+=u[0];t[1]+=u[1]+A*u[0];t[2]+=u[2]+B*u[0];t[3]+=u[3]+A*u[2]+B*u[1];
  }
 }return z[count-1][3];
}
function replay(){
 let comparisons=0,integers=0,strict=0;const examples=[];
 for(let n=4;n<=11;n++){
  const N=n-1,identity=Array.from({length:N},(_,i)=>i+1);
  const orders=[identity];for(let k=1;k<N;k++)orders.push([...identity.slice(k),...identity.slice(0,k)]);
  for(let k=0;k<N-1;k++){const p=identity.slice();[p[k],p[k+1]]=[p[k+1],p[k]];orders.push(p);}
  for(let step=0;step<4;step++){
   const a=identity.map(d=>step===0?d:step===1?+(d>=N-1):step===2?+(d>=N):d*d);
   const b=identity.map(d=>step===0?d*d:step===1?+(d>=N):step===2?+(d>=N):d);
   const orig=direct(n,[0,...a],[0,...b]);
   for(const w of orders){const A=[0,...w.map(j=>a[j-1])],B=[0,...w.map(j=>b[j-1])],h=formula(n,A,B),q=direct(n,A,B);
    if(q!==h||h<orig)throw Error("mixed coefficient mismatch");
    comparisons++;if(q>orig)strict++;integers+=4*(2**n);
   }
   if(step===0)examples.push([n,String(orig)]);
  }
 }
 return {orders:[4,11],comparisons,strict,subsetIntegerCoordinates:integers,naturalLinearQuadraticExamples:examples};
}
module.exports={fixedFree,formula,direct,replay};
if(require.main===module)console.log(JSON.stringify(replay()));
