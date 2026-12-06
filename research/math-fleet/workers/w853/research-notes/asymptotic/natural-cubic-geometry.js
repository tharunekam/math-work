'use strict';
const {approximate,grams}=require('./cutoff-350-calibration');
const T=100000,TB=BigInt(T),S=10n**9n,F=1000001n,G=1000000n;
function floor(x,d){return x>=0n?x/d:-((-x+d-1n)/d);}
function ratio(n,k){let a=1n,b=1n;for(let i=0;i<k;i++){a*=BigInt(n);b*=BigInt(n-i);}return [a,b];}
function combine(a,x,b,y){
  return Number((a[0]*BigInt(x)*b[1]+b[0]*BigInt(y)*a[1])/(a[1]*b[1]));
}
function dimension(n) {
  if (!Number.isInteger(n)||n<21||n>999)throw Error('uncalibrated order');
  const N=BigInt(n),a=approximate(n);
  grams(a);
  const P=new Int32Array(n*n),Q=new Int32Array(n*n),R=new Int32Array(n*n),v=new Int32Array(n);
  const low=N*S*S*G*G,high=N*S*S*F*F;
  let err=0, minP=2*T;
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
    const prod=a[i]*a[j]*BigInt(i-j);
    const l=Number(floor((low-prod*F*F)*TB,low));
    const h=-Number(floor((prod*G*G-high)*TB,high));
    const m=Math.floor((h+l)/2);
    if(Math.abs(m)>2*T)throw Error('matrix norm');
    P[i*n+j]=m;P[j*n+i]=m;minP=Math.min(minP,l);err=Math.max(err,h-m,m-l);
  }
  function round(sum){
    const den=n*T,x=Math.trunc(sum/den);
    if(!Number.isSafeInteger(sum)||!Number.isSafeInteger(x*den)||Math.abs(x*den-sum)>den)throw Error('rounding bound');
    return x;
  }
  // |P|, |Q|, |R| < 2 in these grid operations. Each integer dot product
  // contains at most 999 terms of size 4*10^10, safely below 2^53.
  function multiply(A,B,C){
    for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
      let total=0;
      for(let k=0;k<n;k++)total+=A[i*n+k]*B[j*n+k];
      const m=round(total);if(Math.abs(m)>2*T)throw Error('matrix product bound');
      C[i*n+j]=m;C[j*n+i]=m;
    }
  }
  multiply(P,P,Q);multiply(P,Q,R);
  const e2=3*err+1,e3=2*e2+err+1;
  let diag=0;
  for(let i=0;i<n;i++){
    let total=0;for(let k=0;k<n;k++)total+=P[i*n+k]*Q[k*n+k];
    v[i]=round(total);diag+=Q[i*n+i];
  }
  if(diag<0 || diag>n*T)throw Error('nominal trace');
  const A3=ratio(n,3),A4=ratio(n,4),A5=ratio(n,5),zero=[0n,1n];
  if(A5[0]>2n*A5[1])throw Error('dimension multiplier');
  // A3 + A5 * (nominal trace)/2.
  const coeff=[2n*N*TB*A3[0]*A5[1]+A3[1]*A5[0]*BigInt(diag),
               2n*N*TB*A3[1]*A5[1]];
  const C=new Int32Array(n*n),E=new Int32Array(n*n),off=new Int32Array(n);
  for(let i=0;i<n;i++){
    off[i]=combine(A4,Q[i*n+i],A5,v[i]);
    for(let j=0;j<n;j++){
      C[i*n+j]=combine(coeff,P[i*n+j],A5,R[i*n+j]);
      E[i*n+j]=combine(A4,Q[i*n+j],zero,0);
    }
  }
  let most=0;
  for(let u=0;u<n;u++)for(let w=0;w<n;w++)if(w!==u) {
    let first=-1e10,second=-1e10,ell=-1e10;
    for(let j=0;j<n;j++) {
      const d=C[u*n+j]-C[w*n+j];
      if(d>=first){second=first;first=d;}else if(d>second)second=d;
      if(j!==u&&j!==w)ell=Math.max(ell,E[u*n+j]-E[w*n+j]);
    }
    most=Math.max(most,off[u]-off[w]+first+second+ell);
  }
  const ec=3*err+e2+2*e3+1,ee=2*e2+1,eo=2*e2+2*e3+1;
  const diagVals=Array.from({length:n},(_,i)=>Q[i*n+i]);
  return {order:n,units:T,numericalEntryError:err,normalizedLeadingRangeUnits:most+2*eo+4*ec+2*ee,
    rowLowerUnits:Math.floor((Math.min(...diagVals)-e2)*1000/T),
    rowUpperUnits:Math.ceil((Math.max(...diagVals)+e2)*1000/T),
    entryUnits:Math.ceil((T-minP)*1000/T)};
}
module.exports={dimension};
if(require.main===module)console.log(JSON.stringify(dimension(Number(process.argv[2])),null,2));
