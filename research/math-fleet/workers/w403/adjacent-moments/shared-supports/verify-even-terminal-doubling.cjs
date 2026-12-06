#!/usr/bin/env node
"use strict";

function verifyDoubling(){
  function v2(n){if(n===0n)return Infinity;const x=n<0n?-n:n;return (x&-x).toString(2).length-1;}
  function vfac(n){return n-n.toString(2).replaceAll('0','').length;}
  function coefficients(roots,b,limit){
    const a=Array(limit+1).fill(0n);a[0]=1n;
    for(const root of roots){const r=BigInt(root);for(let i=limit;i>=1;i--)a[i]+=r*a[i-1];}
    const d=[1n],B=BigInt(b);
    for(let n=1;n<=limit;n++){
      let sum=0n,factor=1n;
      for(let j=1;j<=n;j++){
        sum+=(BigInt(j)*(B+1n)-BigInt(n)*B)*a[j]*factor*d[n-j];
        factor*=B*BigInt(n-j);
      }
      d.push(sum);
    }
    return d;
  }
  const vals=(d,b,j)=>v2(d[j])-j*v2(BigInt(b))-vfac(j);
  let sampleValues=0,tailCoefficients=0,translatedRootZeroes=0;
  const bs=[2,4,6,8,10,14,18,24];
  for(const b of bs)for(const k of [2,4,8,16,32,64]){
    const g=b*k;
    for(const p of [-g-1,-g,-9,-1,0,1,4,17,1301]){
      const roots=Array.from({length:g},(_,i)=>p+i+1);
      const d=coefficients(roots,b, k>=4?2*k:k);
      if(vals(d,b,k)!==k-2)throw Error('valuation '+[k,b,p,vals(d,b,k)]);
      sampleValues++;
      if(k<4)continue;
      if(d[k+1]!==0n)throw Error('unexpected simple pole');
      translatedRootZeroes++;
      for(let j=k+2;j<=2*k;j++){
        if(vals(d,b,j)<k-3)throw Error('Laurent coefficient '+[k,b,p,j]);
        tailCoefficients++;
      }
    }
  }
  function factorialBound(m,t){
    let sum=0;for(let d=2;d<=m;d*=2)sum+=Math.max(Math.floor(m/d)-t,0);
    return sum;
  }
  let boundRows=0;
  for(let a=2;a<=16;a++)for(let n=1;n<=512;n++){
    const m=2**a;
    if(a*n-n-vfac(n)+factorialBound(m,n-1)<m-3)throw Error('integer estimate');
    boundRows++;
  }
  let dividedDifferences=0,digit=97;
  function draw(k){digit=(48271*digit)%2147483647;return digit%k;}
  for(const m of [4,8,16,32])for(let experiment=0;experiment<48;experiment++){
    const p=draw(63)-31,n=1+draw(m+3),h=1+draw(m),j=m-n+h;
    if(j<0)continue;
    const v=Array(j+1).fill(0n);v[0]=1n;
    for(let i=1;i<=m;i++)for(let t=j;t>=1;t--)v[t]+=BigInt(p+i)*v[t-1];
    for(let i=0;i<n;i++){
      const r=BigInt(p+1+draw(m));
      for(let t=1;t<=j;t++)v[t]-=r*v[t-1];
    }
    if(v2(v[j])<factorialBound(m,n-1))throw Error('divided-difference bound');
    dividedDifferences++;
  }
  let quartics=0,quarticDyadic=0;
  for(let b=2;b<=80;b++)for(const p of [-17,-1,0,1,7,123]){
    const g=4*b,B=BigInt(b),G=BigInt(g),u=BigInt(2*p+g+1);
    const num=45n*u**4n-30n*(G*G-1n)*u*u+(G*G-1n)*(G*G+11n);
    const roots=Array.from({length:g},(_,i)=>p+i+1);
    const d=coefficients(roots,b,4);
    if(720n*d[4]!==24n*B**4n*num)throw Error('quartic formula');
    if(45n*(3n*u*u-(G*G-1n))**2n-9n*num!==36n*(G*G-1n)*(G*G-4n))throw Error('quartic square completion');
    if(b%2===0){if(v2(num)!==6)throw Error('quartic parity');quarticDyadic++;}
    quartics++;
  }
  return {rootOrders:bs,degrees:[2,4,8,16,32,64],sampleValues,tailCoefficients,translatedRootZeroes,boundRows,dividedDifferences,quartics,quarticDyadic}
}

console.log(JSON.stringify(verifyDoubling(), null, 2));
