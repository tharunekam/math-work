'use strict';
function integerScales(n){
 let a=Array(n).fill(2);
 for(let t=0;t<170;t++)a=a.map((v,i)=>Math.sqrt(n*n*v/a.reduce((total,w,j)=>total+Math.abs(i-j)*w,0)));
 const c=a.map((v,i)=>BigInt(Math.round(5e11*(v+a[n-1-i]))));
 const N=BigInt(n),Q=10n**12n,den=N*N*Q*Q,abs=x=>x<0n?-x:x;
 const A=c.map((v,i)=>c.map((w,j)=>v*w*BigInt(Math.abs(i-j)))),r=A.map(row=>row.reduce((u,v)=>u+v,0n));
 if(c.some((v,i)=>v!==c[n-1-i]||v<=0n)||r.some(x=>abs(x-den)*10n**12n>2n*den))throw Error('natural physical scales');
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const ov=A[i].reduce((s,x,k)=>s+(x*r[j]<A[j][k]*r[i]?x*r[j]:A[j][k]*r[i]),0n);if(10n*ov<3n*r[i]*r[j])throw Error('positive row overlap');}
 return c;
}
module.exports={integerScales};