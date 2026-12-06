"use strict";
const {divisors,totient,mobius}=require("./parity-spectrum");
function construct(){
 const T=10080,periods=[32,12,5,7,9],p=new Int8Array(T);p[0]=1;
 for(let k=1;k<=9;k++)for(let n=k;n<T;n++)p[n]^=p[n-k];
 const offsets=[],pivots=new Map();let dim=0;
 for(const d of periods){offsets.push(dim);dim+=d;}
 const rhsBit=1n<<BigInt(dim);
 for(let n=0;n<T;n++){
  let a=p[n]?rhsBit:0n;
  periods.forEach((d,i)=>a|=1n<<BigInt(offsets[i]+n%d));
  for(let j=0;j<dim;j++)if(a&(1n<<BigInt(j))){
   if(!pivots.has(j)){pivots.set(j,a);a=0n;break;}
   a^=pivots.get(j);
  }
  if(a===rhsBit)throw Error("failed parity decomposition");
 }
 let solution=0n;
 for(let j=dim-1;j>=0;j--)if(pivots.has(j)){
  let v=pivots.get(j),a=v&solution,s=Number(!!(v&rhsBit));
  while(a){a&=a-1n;s^=1;}if(s)solution|=1n<<BigInt(j);
 }
 const words=periods.map((d,i)=>Array.from({length:d},(_,j)=>solution&(1n<<BigInt(offsets[i]+j))?-1:1));
 const fund=w=>divisors(w.length).find(d=>w.every((z,i)=>z===w[i%d]));
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const ds=divisors(T);
 function spectral(c){
  let e=new Map();for(let d of ds){const a=Array(d).fill(0);for(let n=0;n<T;n++)a[n%d]+=c[n];e.set(d,a.reduce((v,x)=>v+x*x,0));}
  const orders=ds.filter(q=>divisors(q).reduce((v,d)=>v+d*mobius(q/d)*e.get(d),0)>0);
  return {orders,degree:orders.reduce((v,d)=>v+totient(d),0)};
 }
 const candidates=[];
 for(let mask=0;mask<16;mask++){
  const A=Array(T).fill(1),B=Array(T).fill(1);
  for(let n=0;n<T;n++)for(let j=0;j<5;j++)((mask>>j)&1?A:B)[n]*=words[j][n%periods[j]];
  const a=fund(A),b=fund(B),h=gcd(a,b);
  const gauges=h<=9?2**(h-1):1;
  for(let u=0;u<gauges;u++){
   let C=A.map((v,n)=>(v-B[n])/2*((n%h>0&&(u>>(n%h-1)&1))?-1:1));
   if(C[0]===-1)C=C.map(x=>-x);
   if(C[0]!==1||C.some((x,n)=>x*x!==p[n]))throw Error("invalid signing of parity");
   candidates.push({mask,u,h,a,b,...spectral(C),prefix:C.slice(0,180)});
  }
 }
 return {rank:pivots.size,periods,words,candidates};
}
module.exports={construct};