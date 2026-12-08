"use strict";
function mulmod(a,b,p){if(p<94906265)return a*b%p;const hi=Math.floor(b/16384),lo=b%16384;return (a*hi%p*16384+a*lo)%p;}
function powmod(a,e,p){let z=1;while(e){if(e%2)z=mulmod(z,a,p);a=mulmod(a,a,p);e=Math.floor(e/2);}return z;}
function gcd(a,b){while(b){let v=a%b;a=b;b=v;}return a;}
function scanPeriod(n,lo,hi,H,maxDegree){
 if(hi>10000000000)throw Error("numeric multiplication range");
 const primes=[],s=new Uint8Array(Math.floor(Math.sqrt(hi))+2);
 for(let q=2;q<s.length;q++)if(!s[q]){primes.push(q);for(let j=q*q;j<s.length;j+=q)s[j]=1;}
 const ef=[];let k=H;for(let q=2;q*q<=k;q++)if(k%q===0){ef.push(q);while(k%q===0)k/=q;}if(k>1)ef.push(k);
 const orders={};let primeCount=0,tests=0;
 for(let start=lo;start<=hi;start+=500000){const end=Math.min(hi,start+499999),flags=new Uint8Array(end-start+1);
  for(const q of primes)for(let j=Math.max(q*q,Math.ceil(start/q)*q);j<=end;j+=q)flags[j-start]=1;
  for(let i=0;i<flags.length;i++)if(!flags[i]){const q=start+i;if(q<2)continue;primeCount++;
   let d=gcd(H,q-1);const b=Number(n%BigInt(q));tests++;if(powmod(b,d,q)!==1)continue;
   for(const p of ef)while(d%p===0&&powmod(b,d/p,q)===1)d/=p;
   if(d>maxDegree||q<=d+1)continue;
   const Q=BigInt(q),B=n%Q;function slow(e){let z=1n,x=B;while(e){if(e%2)z=z*x%Q;x=x*x%Q;e=Math.floor(e/2);}return z;}
   if(slow(d)!==1n||ef.some(p=>d%p===0&&slow(d/p)===1n))throw Error("order verification");
   (orders[d]??=[]).push(q);
  }}
 return {lo,hi,period:H,maxDegree,primeCount,tests,orders};
}
module.exports={scanPeriod};
