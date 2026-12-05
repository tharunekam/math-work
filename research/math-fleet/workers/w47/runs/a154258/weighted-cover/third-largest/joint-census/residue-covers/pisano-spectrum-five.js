#!/usr/bin/env node
"use strict";

// Exhaust all primes of each specified exact Pisano period. The primitive
// integer is computed directly from Fibonacci numbers. Prime certificates
// below contain complete factorizations of n-1 and an order-(n-1) witness.
const factors = {
  "486": [
    "59779",
    "120074026624398979403194983601"
  ],
  "540": [
    "1114769954367361"
  ],
  "648": [
    "1828620361",
    "6782976947987"
  ],
  "972": [
    "448607550257",
    "16000411124306403070561"
  ]
};
const certificates = {
  "2": {
    "n": "2",
    "base": true
  },
  "3": {
    "n": "3",
    "w": "2",
    "n_minus_one": [
      "2"
    ]
  },
  "5": {
    "n": "5",
    "w": "2",
    "n_minus_one": [
      "2",
      "2"
    ]
  },
  "7": {
    "n": "7",
    "w": "3",
    "n_minus_one": [
      "2",
      "3"
    ]
  },
  "11": {
    "n": "11",
    "w": "2",
    "n_minus_one": [
      "2",
      "5"
    ]
  },
  "13": {
    "n": "13",
    "w": "2",
    "n_minus_one": [
      "2",
      "2",
      "3"
    ]
  },
  "17": {
    "n": "17",
    "w": "3",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2"
    ]
  },
  "19": {
    "n": "19",
    "w": "2",
    "n_minus_one": [
      "2",
      "3",
      "3"
    ]
  },
  "29": {
    "n": "29",
    "w": "2",
    "n_minus_one": [
      "2",
      "2",
      "7"
    ]
  },
  "31": {
    "n": "31",
    "w": "3",
    "n_minus_one": [
      "2",
      "3",
      "5"
    ]
  },
  "41": {
    "n": "41",
    "w": "6",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "5"
    ]
  },
  "53": {
    "n": "53",
    "w": "2",
    "n_minus_one": [
      "2",
      "2",
      "13"
    ]
  },
  "71": {
    "n": "71",
    "w": "7",
    "n_minus_one": [
      "2",
      "5",
      "7"
    ]
  },
  "73": {
    "n": "73",
    "w": "5",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "3",
      "3"
    ]
  },
  "83": {
    "n": "83",
    "w": "2",
    "n_minus_one": [
      "2",
      "41"
    ]
  },
  "103": {
    "n": "103",
    "w": "5",
    "n_minus_one": [
      "2",
      "3",
      "17"
    ]
  },
  "107": {
    "n": "107",
    "w": "2",
    "n_minus_one": [
      "2",
      "53"
    ]
  },
  "113": {
    "n": "113",
    "w": "3",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "7"
    ]
  },
  "151": {
    "n": "151",
    "w": "6",
    "n_minus_one": [
      "2",
      "3",
      "5",
      "5"
    ]
  },
  "193": {
    "n": "193",
    "w": "5",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "2",
      "2",
      "3"
    ]
  },
  "199": {
    "n": "199",
    "w": "3",
    "n_minus_one": [
      "2",
      "3",
      "3",
      "11"
    ]
  },
  "227": {
    "n": "227",
    "w": "2",
    "n_minus_one": [
      "2",
      "113"
    ]
  },
  "293": {
    "n": "293",
    "w": "2",
    "n_minus_one": [
      "2",
      "2",
      "73"
    ]
  },
  "419": {
    "n": "419",
    "w": "2",
    "n_minus_one": [
      "2",
      "11",
      "19"
    ]
  },
  "443": {
    "n": "443",
    "w": "2",
    "n_minus_one": [
      "2",
      "13",
      "17"
    ]
  },
  "457": {
    "n": "457",
    "w": "13",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "3",
      "19"
    ]
  },
  "587": {
    "n": "587",
    "w": "2",
    "n_minus_one": [
      "2",
      "293"
    ]
  },
  "619": {
    "n": "619",
    "w": "2",
    "n_minus_one": [
      "2",
      "3",
      "103"
    ]
  },
  "953": {
    "n": "953",
    "w": "3",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "7",
      "17"
    ]
  },
  "1061": {
    "n": "1061",
    "w": "2",
    "n_minus_one": [
      "2",
      "2",
      "5",
      "53"
    ]
  },
  "2389": {
    "n": "2389",
    "w": "2",
    "n_minus_one": [
      "2",
      "2",
      "3",
      "199"
    ]
  },
  "3617": {
    "n": "3617",
    "w": "3",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "2",
      "113"
    ]
  },
  "5779": {
    "n": "5779",
    "w": "2",
    "n_minus_one": [
      "2",
      "3",
      "3",
      "3",
      "107"
    ]
  },
  "17609": {
    "n": "17609",
    "w": "3",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "31",
      "71"
    ]
  },
  "32189": {
    "n": "32189",
    "w": "2",
    "n_minus_one": [
      "2",
      "2",
      "13",
      "619"
    ]
  },
  "59779": {
    "n": "59779",
    "w": "10",
    "n_minus_one": [
      "2",
      "3",
      "3",
      "3",
      "3",
      "3",
      "3",
      "41"
    ]
  },
  "80627": {
    "n": "80627",
    "w": "2",
    "n_minus_one": [
      "2",
      "7",
      "13",
      "443"
    ]
  },
  "100747": {
    "n": "100747",
    "w": "2",
    "n_minus_one": [
      "2",
      "3",
      "3",
      "29",
      "193"
    ]
  },
  "152897": {
    "n": "152897",
    "w": "3",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "2",
      "2",
      "2389"
    ]
  },
  "201121": {
    "n": "201121",
    "w": "11",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "2",
      "3",
      "5",
      "419"
    ]
  },
  "263129": {
    "n": "263129",
    "w": "3",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "31",
      "1061"
    ]
  },
  "2011211": {
    "n": "2011211",
    "w": "10",
    "n_minus_one": [
      "2",
      "5",
      "201121"
    ]
  },
  "3955001": {
    "n": "3955001",
    "w": "6",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "5",
      "5",
      "5",
      "5",
      "7",
      "113"
    ]
  },
  "29420747": {
    "n": "29420747",
    "w": "2",
    "n_minus_one": [
      "2",
      "457",
      "32189"
    ]
  },
  "142380037": {
    "n": "142380037",
    "w": "5",
    "n_minus_one": [
      "2",
      "2",
      "3",
      "3",
      "3955001"
    ]
  },
  "1828620361": {
    "n": "1828620361",
    "w": "11",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "3",
      "3",
      "3",
      "3",
      "5",
      "7",
      "80627"
    ]
  },
  "56563464519948259": {
    "n": "56563464519948259",
    "w": "2",
    "n_minus_one": [
      "2",
      "3",
      "3",
      "3",
      "83",
      "151",
      "587",
      "142380037"
    ]
  },
  "120074026624398979403194983601": {
    "n": "120074026624398979403194983601",
    "w": "7",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "3",
      "3",
      "3",
      "3",
      "3",
      "5",
      "5",
      "83",
      "263129",
      "56563464519948259"
    ]
  },
  "1114769954367361": {
    "n": "1114769954367361",
    "w": "13",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "2",
      "2",
      "2",
      "3",
      "3",
      "3",
      "5",
      "17",
      "17",
      "19",
      "19",
      "107",
      "5779"
    ]
  },
  "6782976947987": {
    "n": "6782976947987",
    "w": "2",
    "n_minus_one": [
      "2",
      "41",
      "227",
      "3617",
      "100747"
    ]
  },
  "448607550257": {
    "n": "448607550257",
    "w": "3",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "953",
      "29420747"
    ]
  },
  "23370617748293": {
    "n": "23370617748293",
    "w": "2",
    "n_minus_one": [
      "2",
      "2",
      "19",
      "152897",
      "2011211"
    ]
  },
  "16000411124306403070561": {
    "n": "16000411124306403070561",
    "w": "7",
    "n_minus_one": [
      "2",
      "2",
      "2",
      "2",
      "2",
      "3",
      "3",
      "3",
      "3",
      "3",
      "5",
      "17609",
      "23370617748293"
    ]
  }
};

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
