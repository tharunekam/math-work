'use strict';
const data=require('./witnesses.json');
function verify(primeSurvey,brent,trees) {
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const modpow=(a,e,m)=>{let z=1n;for(;e>0n;e>>=1n,a=a*a%m)if(e%2n)z=z*a%m;return z};
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
 const Y=2n**3328n+1n,X=10321n;
 const core=[3,5,7,19,31],forbidden=new Set(),hist=[];
 for(const {p,data} of primeSurvey){
   assert(prime(p)&&p!==2&&p!==13,"survey index");
   assert(data.length===2&&data[0].d===p&&data[1].d===13*p,"layer pair");
   for(const layer of data){
     const order=BigInt(512*layer.d);
     for(const hit of layer.outputs){
       const q=BigInt(hit.q);
       assert(q===order*BigInt(hit.k)+1n&&prime(Number(q))&&Number.isSafeInteger(Number(q)),"witness prime");
       assert(modpow(2n,order/2n,q)===q-1n&&modpow(2n,order,q)===1n,"order parity");
       for(const divisor of [2,p,13])if(order%BigInt(divisor)===0n)assert(modpow(2n,order/BigInt(divisor),q)!==1n,"short order");
       assert(gcd(q,Y*X)===1n,"already a designated repeat");
       const bad=core.filter(s=>(q+1n)%BigInt(s)===0n);
       assert(JSON.stringify(bad)===JSON.stringify(hit.core),"saturated core");
       if(bad.length){forbidden.add(p);hist.push({p,prime:hit.q,saturated:bad})}
     }
   }
 }
 for(const row of brent){
   const p=row.m,q=BigInt(row.q);
   assert(q>1n&&modpow(2n,BigInt(256*p),q)===q-1n&&gcd(q,Y*X)===1n,"extra factor layer");
   if(q%3n===2n){assert(row.bad.includes("3"),"factor parity")}
   else {
     const known=new Set(["2"]);
     for(const cert of trees[String(p)]){
       const n=BigInt(cert.p),a=BigInt(cert.generator);let n1=1n;
       for(const [rt,mult] of Object.entries(cert.factorization)){
         const r=BigInt(rt);
         assert(known.has(rt)&&Number.isInteger(mult)&&mult>0&&gcd(modpow(a,(n-1n)/r,n)-1n,n)===1n,"Lucas factor");
         n1*=r**BigInt(mult);
       }
       assert(n1===n-1n&&modpow(a,n1,n)===1n,"Lucas order");known.add(String(n));
     }
     assert(known.has(row.q)&&core.some(s=>(q+1n)%BigInt(s)===0n),"extra prime");
   }
   forbidden.add(p);
 }
 const excluded=[...forbidden].sort((a,b)=>a-b);
 assert(new Set(hist.map(z=>z.prime)).size===hist.length,"overlapping orders");
 assert(hist.length===44&&excluded.length===33,"expected finite certificate size");
 return {excluded,saturatedPrimeWitnesses:hist.length,additionalPublishedDivisors:brent.length};
}
const result=verify(data.survey,data.brent,data.pratt);
require('node:assert/strict').deepEqual(result,data.result);
console.log(JSON.stringify(result));
