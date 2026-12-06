"use strict";
const data=require("./four-ell-prime-data.json");
const {check}=require("./verify-norm-search");
const {primes}=require("./four-ell-crt");
const need=(b,msg)=>{if(!b)throw Error(msg);};
check({certificates:data.certificates,orders:[],cofactors:[],limitOrder:0,limitCofactor:1,cyclotomicFactors:{}});
let product=1n;const elig=[];
for(const t of data.factors){need(!!data.certificates[t],"missing factor certificate");const q=BigInt(t);product*=q;if(q%8n===1n)elig.push(q);}
need(product===3n**256n-1n&&elig.length===11&&new Set(elig).size===11&&elig.every(p=>primes.includes(p)),"factor product or eligible set");
for(const row of data.smallCases){const l=BigInt(row.ell),k=4n*l,e=k**4n,N=e+1n;let r=1n;for(const bit of e.toString(2)){r=r*r%N;if(bit==="1")r=r*3n%N;}let d=2n;while(d*d<=N&&N%d!==0n)d++;
need(String(N)===row.N&&String(r)===row.residue&&(d*d>N)===row.prime&&(r!==1n||row.prime),"small case");}
console.log("Verified all factors, multiplicities, eligible primes, and small candidates.");
