"use strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function power(a,e,m){let r=1n;while(e){if(e%2n)r=r*a%m;a=a*a%m;e/=2n;}return r%m;}
function verify(inventory,cert){
 const proved=new Set();
 function prime(p){
   if(proved.has(p))return;
   const n=BigInt(p),r=cert.pratt[p];if(!r)throw Error("missing prime certificate");
   if(n===2n){if(!r.base)throw Error("prime two");proved.add(p);return;}
   const g=BigInt(r.generator),f=Object.entries(r.factorization);let product=1n;
   for(const [q,e] of f){prime(q);product*=BigInt(q)**BigInt(e);}
   if(product!==n-1n||power(g,n-1n,n)!==1n||f.some(([q])=>gcd(power(g,(n-1n)/BigInt(q),n)-1n,n)!==1n))throw Error("Lucas certificate");
   proved.add(p);
 }
 if(inventory.maxLocalOrder!==220||inventory.passingModuli.length!==1||inventory.fourthPowerWitnesses.length)throw Error("subsets");
 const N=BigInt(inventory.passingModuli[0]),A=N/2n;
 const primes=cert.localFactors.map(r=>[BigInt(r[0]),BigInt(r[1])]);
 if(primes.reduce((t,[p])=>t*p,1n)!==A)throw Error("base factors");
 for(const [p,e] of primes){
    if(power(3n,e,p)!==1n)throw Error("local order");
    for(let j=1n;j<e;j++)if(e%j===0n&&power(3n,j,p)===1n)throw Error("local order not exact");
 }
 const lower=primes.reduce((t,[p,e])=>t*e/gcd(t,e),1n);
 let choices=[1n],total=1n;
 for(const [p,e] of Object.entries(cert.factorization)){
   prime(p);const old=choices.slice();let qp=1n;
   for(let j=1;j<=e;j++){qp*=BigInt(p);choices.push(...old.map(x=>x*qp));}
   total*=qp;
 }
 if(total!==N-1n)throw Error("outlier ceiling factorization");
 choices=choices.filter(v=>v%lower===0n).sort((a,b)=>a<b?-1:1);
 if(JSON.stringify(choices.map(String))!==JSON.stringify(cert.possibleOrders))throw Error("enumeration");
 return {cofactor:String(A),minimalGlobalOrder:String(lower),possibleGlobalOrders:choices.length,largest:String(choices.at(-1)),recursivePrimeCertificates:proved.size,originalRootVerdict:null};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(require("./orders-220.json"),require("./proper-orders-220.json")),null,2));
