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

function ceil(a,b){return a<0n?a/b:(a+b-1n)/b;}
function verify(first,last){
 const U=1000000000n,E=1000001n,F=1000000n,A=100000n,H=10000000n,rows=[];
 for(let n=first;n<=last;n++){
  const w=approximate(n),N=BigInt(n),den=U*U*F*F*E*E,ratio=w.map(x=>[Number(x*x*F*F*A/(U*U*E*E)),Number(ceil(x*x*E*E*A,U*U*F*F))]);
  const lo=Array.from({length:n},()=>new Float64Array(n)),hi=lo.map(r=>r.slice());
  for(let j=0;j<n;j++)for(let k=0;k<n;k++){const v=w[j]*w[k],u=v*F**4n,h=v*E**4n,dist=BigInt(Math.abs(j-k)),dd=den*den*N*N;
   lo[j][k]=-Number(ceil(H*(dist*h*h-u*den*N),dd));hi[j][k]=Number(ceil(H*(h*den*N-dist*u*u),dd));}
  const list=Array.from({length:n},(_,d)=>Array.from({length:n},(_,i)=>[i-d,i+d,i-d-1,i+d+1].map((j,l)=>[j,l<2?1:-1]).filter(a=>a[0]>=0&&a[0]<n)));
  let diag=0,off=0;for(let d=1;d<n-1;d++)for(let e=d;e<n-1;e++){let s=0;
   for(let i=0;i<n;i++){let v=0;for(const[j,g]of list[d][i])for(const[k,h]of list[e][i])v+=g===h?hi[j][k]:-lo[j][k];s+=v*(v<0?ratio[i][0]:ratio[i][1]);}
   if(!Number.isSafeInteger(s))throw Error("sum magnitude");
   if(d===e)diag=Math.max(diag,s);else off=Math.max(off,s);
  }rows.push({order:n,diagonal:diag,offDiagonal:off});}
 return {orders:[first,last],units:1000000000000,diagonal:Math.max(...rows.map(r=>r.diagonal)),offDiagonal:Math.max(...rows.map(r=>r.offDiagonal)),rows};
}
module.exports={verify};