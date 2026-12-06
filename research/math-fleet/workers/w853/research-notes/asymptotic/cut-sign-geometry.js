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
 const E=1000001n,F=1000000n,U=1000000000n,unit=1000000000n;
 function ceil(a,b){return a>=0n?(a+b-1n)/b:a/b;}
 const rows=[];
 for(let n=first;n<=last;n++){
  const a=approximate(n),N=BigInt(n),c=[0n],upper=[0n],lower=[0n],den=E*E*F*F*U*U;
  let H=0n,diff=0n;
  const sign=i=>Math.sign(n-1-2*i);
  for(let d=1;d<n;d++){
   let pos=0n,neg=0n;for(let i=0;i+d<n;i++){const p=sign(i)*sign(i+d),v=2n*a[i]*a[i+d];if(p>0)pos+=v;if(p<0)neg+=v;}
   lower[d]=pos*F**4n-neg*E**4n;upper[d]=pos*E**4n-neg*F**4n;H+=BigInt(d)*upper[d];
   if(d>1){const v=upper[d-1]-lower[d];if(v>diff)diff=v;}
  }
  rows.push({order:n,cutUpper:Number(ceil(H*unit,den*N*N*N)),adjacentDifferenceUpper:Number(ceil(diff*unit,den))});
 }
 return {orders:[first,last],units:Number(unit),cutUpper:Math.max(...rows.map(r=>r.cutUpper)),adjacentDifferenceUpper:Math.max(...rows.map(r=>r.adjacentDifferenceUpper)),rows};
}
module.exports={verify};
