#!/usr/bin/env node
"use strict";

// Recompute the Fibonacci-period census and verify every arithmetic certificate.
const { factors, certificates } = require("./pisano-six-certificate.json");
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function powmod(a,k,m){
  let z=1n;
  while(k>0n){if(k%2n)z=z*a%m;a=a*a%m;k/=2n;}
  return z;
}
function fib(n){
  if(n===0)return [0n,1n];
  const [a,b]=fib(Math.floor(n/2)),c=a*(2n*b-a),d=a*a+b*b;
  return n%2 ? [d,c+d] : [c,d];
}
function G(n){const [a,b]=fib(n);return gcd(a,b-1n);}
function basePrimes(n){
  const result=[];
  for(let q=2;q<=n;q++)if(n%q===0){result.push(q);while(n%q===0)n/=q;}
  return result;
}
const verified=new Set();
function prime(n){
  if(verified.has(n))return;
  const cert=certificates[String(n)];
  if(!cert||BigInt(cert.n)!==n)throw Error("missing certificate for "+n);
  if(n===2n){if(!cert.base)throw Error("invalid base");verified.add(n);return;}
  const was=cert.n_minus_one.map(BigInt),w=BigInt(cert.w);
  if(was.reduce((a,b)=>a*b,1n)!==n-1n)throw Error("n-1 factorization for "+n);
  if(!(1n<w&&w<n)||powmod(w,n-1n,n)!==1n)throw Error("invalid witness for "+n);
  for(const q of new Set(was)){
    if(!(2n<=q&&q<n))throw Error("invalid recursion");
    prime(q);
    if(gcd(powmod(w,(n-1n)/q,n)-1n+n,n)!==1n)throw Error("order test for "+n);
  }
  verified.add(n);
}
const result=[];
for(const [td,ff] of Object.entries(factors)){
  const T=Number(td),qs=basePrimes(T),full=G(T);
  let part=full;
  for(const q of qs){
    const earlier=G(T/q);
    let common;
    while((common=gcd(part,earlier))>1n)part/=common;
  }
  const ps=ff.map(BigInt);
  if(ps.reduce((a,b)=>a*b,1n)!==part)throw Error("primitive product for "+T);
  for(const p of ps){
    prime(p);
    if(full%p!==0n||qs.some(q=>G(T/q)%p===0n))throw Error("incorrect exact period");
  }
  result.push({T,primitive:String(part),primes:[...new Set(ff)]});
}
console.log(JSON.stringify({complete:true,verified_primes:verified.size,periods:result},null,2));

