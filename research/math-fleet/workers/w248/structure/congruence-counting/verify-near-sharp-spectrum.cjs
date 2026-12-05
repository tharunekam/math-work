'use strict';
const {mul,power,c2,c3,layers}=require('./verify-extremal-first-spheres.cjs');
const Q=10n**12n,ceil=(a,b)=>(a+b-1n)/b,down=(a,b)=>a*b/Q,up=(a,b)=>ceil(a*b,Q);
function enclosures(){
 const l=[0n],h=[0n];for(let k=1n;k<=5n;k++){let a=Q,b=8n*Q;while(b-a>1n){const m=(a+b)/2n;if(m*m-k*Q*m<=Q**2n)a=m;else b=m;}l.push(a);h.push(b);}
 const al=1348092734578n,au=al+1n;if(al**4n>=l[3]*Q**3n||au**4n<=h[3]*Q**3n)throw Error('alpha');
 // exp(-0.359 log(alpha)/2) in (0.94779,0.94781), via exact integer powers.
 if(94779n**8000n*h[3]**359n>=100000n**8000n*Q**359n||94781n**8000n*l[3]**359n<=100000n**8000n*Q**359n)throw Error('cut');
 const fhi=k=>ceil(h[k]*Q**BigInt(k+1),al**BigInt(k+1));
 for(const digits of [[1],[5],Array(8).fill(2),[4,4,4],[2,2,4,4]]){
  const w=digits.reduce((acc,k)=>up(acc,fhi(k)),Q);if(w>=898200000000n)throw Error('defect');
 }
 for(const k of [2n,3n,4n])for(const j of [2n,3n,4n]){
  const F=(k*j-1n)**2n+k*k+j*j+1n;if(F*Q**6n>=898200000000n**2n*(l[Number(k)]*l[Number(j)])**2n)throw Error('two-step');
 }
 // x=λ−λ²/(1+λ²), y=2−x, z²=1/13 in the C₃ eigenbasis of C₂.
 const vLo=l[3]**2n*Q/(Q**2n+h[3]**2n),vHi=ceil(h[3]**2n*Q,Q**2n+l[3]**2n);
 const xLo=l[3]-vHi,xHi=h[3]-vLo,x4Hi=h[3]+vHi,base=au**6n/Q**5n+1n;
 const tAbs=ceil(Q**3n,l[3]**2n);if(tAbs>=Q/10n||xLo<=2n*Q||xHi>=3n*Q)throw Error('quadratic field');
 const triple=ceil(x4Hi*Q**5n,al**5n)+600000n; // at m+1>=5, |y4|<0.06 α⁵.
 if(ceil((x4Hi-4n*Q)*Q**5n,al**5n)>=60000000000n||triple>=947790000000n)throw Error('triple or one four');
 const doubleLo=(down(xLo,xLo)-ceil(tAbs+1000000000n,13n)-10000000n)*Q/base;
 const singleLo=xLo*Q**3n/au**3n-10000000n;
 if(doubleLo<947830000000n||singleLo<970000000000n)throw Error('two digits or one digit');
 if(94783n*(1000n**2n-2n)<=94781n*1000n**2n)throw Error('trace radius');
 return {doubleRatioLower:doubleLo.toString(),singleRatioLower:singleLo.toString(),excludedRatioUpper:triple.toString()};
}
function traces(){
 const tr=a=>a[0]+a[3],B=k=>power(c3,k);let num=0,small=0;
 for(let m=0;m<=90;m++){
  const seen=new Set();
  for(let u=0;2*u<=m;u++){
   const T=mul(mul(c2,B(u)),mul(c2,B(m-u))),n=tr(T);if(seen.has(n))throw Error('gap pair repeats');seen.add(n);num++;
   if(m<=4&&n>=1000n)throw Error('small exceptions');
  }
 }
 const cases=[[36,12,8],[393,20,8],[62,14,14],[205,18,36],[208,18,36],[677,22,44],[678,22,22],[687,22,44]];
 for(const [n,r,def] of cases){
  const inf=[1,4,11,20,32];while(inf.length<=r)inf.push(inf.at(-1)+inf.at(-2));const actual=layers(n,r,true);
  if(actual.some((v,j)=>v!==inf[j]-(j===r?def:0)))throw Error('physical case '+n);small++;
 }
 return {gapPairs:num,physicalCases:small};
}

console.log(JSON.stringify({inequalities:enclosures(),checks:traces()}));
