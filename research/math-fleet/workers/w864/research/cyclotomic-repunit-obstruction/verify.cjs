"use strict";
const assert=require("node:assert/strict");
function isqrt(n){
  if(n<0n)throw Error("negative radicand");
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}
function primeFactors(n){
 const out=[];for(let p=2;p*p<=n;p++)if(n%p===0){out.push(p);while(n%p===0)n/=p;}
 if(n>1)out.push(n);return out;
}
function val(x,p){let k=0;while(x%p===0n){x/=p;k++;}return k;}
let positive=0,negative=0,negativeEven=0,valuations=0,unitPowers=0;
for(let base=2;base<=320;base++)for(const sign of [1,-1]){
 const a=BigInt(sign*base);let value=1n;
 for(let length=2;length<=72;length++){
  value=1n+a*value;if(length<3)continue;
  if(value<=1n){assert(sign<0&&length%2===0);negativeEven++;continue;}
  const rad=value-1n,s=isqrt(rad);assert(s*s!==rad);
  if(sign===1)positive++;else negative++;
 }
}
for(let b=2;b<=90;b++){
 const B=BigInt(b),prime=primeFactors(b);
 for(const shift of [-1n,1n]){
  const D=B*B+shift;let x=1n,y=0n,norm=1n;
  for(let j=1;j<=120;j++){
   [x,y]=[B*x+D*y,x+B*y];norm *= -shift;unitPowers++;
   assert.equal(x*x-D*y*y,norm);
   if(j%2===0)assert(x%B!==0n);
   else if(shift===-1n){
    for(let pi of prime){let p=BigInt(pi);assert.equal(val(x,p),val(B,p)+val(BigInt(j),p));valuations++;}
   }
   if(j>=2)assert(x>B**BigInt(j));
  }
 }
}
function cyclotomicAt(a,n,cache){
 if(cache.has(n))return cache.get(n);
 let v=a**BigInt(n)-1n;
 for(let d=1;d<n;d++)if(n%d===0){const factor=cyclotomicAt(a,d,cache);assert.equal(v%factor,0n);v/=factor;}
 cache.set(n,v);return v;
}
let cyclotomicChecks=0;
for(let a=2;a<=12;a++){const cache=new Map(),A=BigInt(a);
 for(const p of [3,5,7,11,13,17])for(let f=1;f<=3;f++)for(let e=0;e<=4;e++){
  const index=2**e*p**f;if(index>1500)continue;
  const exponent=(e?2**(e-1):1)*p**(f-1);
  const base=(e?-1n:1n)*A**BigInt(exponent);
  let sum=0n;for(let i=0;i<p;i++)sum=1n+base*sum;
  assert.equal(cyclotomicAt(A,index,cache),sum);
  const root=isqrt(sum-1n);assert(root*root!==sum-1n);cyclotomicChecks++;
 }
}
console.log(JSON.stringify({cyclotomicChecks,positiveBaseRepunits:positive,negativeBasePositiveRepunits:negative,
 negativeBaseEvenLengths:negativeEven,PellUnitPowers:unitPowers,exactPrimeValuations:valuations},null,2));
