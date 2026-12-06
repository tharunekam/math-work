"use strict";
function verify(words,B,N,reference,certificate) {
 const {y,left,bound}=certificate;
 const t=N-B,limits=[[75,1],[91,3],[105,5]];
 if(y.length!==t+3||y.some(c=>!Number.isSafeInteger(c))||N>=2*(B+1))return false;
 const u=y.map(BigInt);
 const rows=words.map((w,i)=>[1n,...Array.from(w.slice(0,Math.floor(B/(i+1))),c=>c==="+"?1n:-1n)]);
 function product(omit){
  let p=Array(N+1).fill(0n);p[0]=1n;
  for(let i=0;i<9;i++)if(i!==omit){
   const a=Array(N+1).fill(0n);
   for(let n=0;n<=N;n++)for(let j=0;j<rows[i].length&&(i+1)*j<=n;j++)
    a[n]+=rows[i][j]*p[n-(i+1)*j];
   p=a;
  }
  return p;
 }
 const abs=z=>z<0n?-z:z,ref=(k,d)=>reference[k-1][d/k-1]==="+"?1n:-1n;
 const base=product(-1),coeff=rows.map((_,i)=>product(i));
 let a=0n,b=0n;for(let n=B+1;n<=N;n++)a+=u[n-B-1]*base[n];
 const p=Array(N+1).fill(0n);p[0]=1n;
 for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)p[n]+=p[n-k];
 for(let n=B+1;n<=N;n++)if(p[n]%2n)b+=abs(u[n-B-1]);
 for(let q=0;q<3;q++){
  const [h,min]=limits[q];let known=0,m=0;
  for(let k=1;k<=9;k+=2)for(let d=k;d<=h;d+=k){
   if(d>B)m++;
   else if(rows[k-1][d/k]!==ref(k,d))known++;
  }
  const need=Math.max(0,min-known);if(need>m)return false;
  a+=u[t+q]*BigInt(need);b+=abs(u[t+q])*BigInt(m-need);
 }
 for(let k=1;k<=9;k++)for(let d=k;d<=N;d+=k)if(d>B){
  let sum=0n;for(let n=d;n<=N;n++)sum+=u[n-B-1]*coeff[k-1][n-d];
  if(k%2)for(let q=0;q<3;q++)if(d<=limits[q][0])sum+=u[t+q]*ref(k,d);
  b+=abs(sum);
 }
 return a===BigInt(left)&&b===BigInt(bound)&&abs(a)>b&&abs(a)-b===BigInt(certificate.margin);
}
module.exports={verify};