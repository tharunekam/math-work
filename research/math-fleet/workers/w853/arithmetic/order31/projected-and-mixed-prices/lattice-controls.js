"use strict";
const run=function latticeChecks(){
let general=0,basic=0;const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const frac=(p,q=1n)=>{if(q<0n){p=-p;q=-q;}const d=gcd(p<0n?-p:p,q);return [p/d,q/d]};
const add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),prod=(a,b)=>frac(a[0]*b[0],a[1]*b[1]),mul=(a,z)=>prod(a,frac(BigInt(z))),pow=(a,v)=>v<0?pow(frac(a[1],a[0]),-v):frac(a[0]**BigInt(v),a[1]**BigInt(v));const B=(n,l)=>{let z=1n;for(let i=1;i<=l;i++)z=z*BigInt(n-i+1)/BigInt(i);return z};const zero=frac(0n),one=frac(1n);
for(const Y of [frac(5n,4n),frac(2n),frac(9n,7n)]){const a=sub(Y,one),r=sub(one,pow(Y,-1));
 for(let k=1;k<=3;k++)for(let m=-4;m<=1;m++){
 let pol=new Map();function pAt(v){if(pol.has(v))return pol.get(v);let x=zero;for(let j=m;j<m+2*k;j++){let term=pow(Y,j);for(let l=m;l<m+2*k;l++)if(l!==j)term=prod(term,frac(BigInt(v-l),BigInt(j-l)));x=add(x,term);}pol.set(v,x);return x;}
 for(let i=0;i<=15;i++)for(let j=0;j<=15;j++){let b=zero;for(let l=0;l<=2*k+1;l++)b=add(b,mul(pow([-r[0],r[1]],l),B(j,l)));for(let v=-j;v<i-j;v++)b=add(b,prod(a,pAt(v)));if(sub(pow(Y,i-j),b)[0]<0n)throw Error('lattice bound');general++;
 if(k===1&&m===-1){let rhs=one;for(const [c,z] of [[a,i],[r,-j],[prod(a,r),B(i,2)],[prod(a,r),-i*j],[pow(r,2),B(j,2)],[pow(r,3),-B(j,3)]])rhs=add(rhs,mul(c,z));if(sub(b,rhs)[0]!==0n)throw Error('basis');basic++;}}
 }
}return {general,basic};};
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
