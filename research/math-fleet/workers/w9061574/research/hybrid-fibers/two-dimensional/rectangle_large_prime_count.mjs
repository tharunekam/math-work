import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

const json=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
const cert=json("rectangle-large-prime-count.json");
const registered=json("rectangle-order-cutoff-61.json");
function areaFloor(B,Y,blockSize){
 const root=Math.floor(Math.sqrt(B)),record=[];let examined=0,individual=0,largest=0n;
 const small=[];for(let p=2;p<=1000;p++){let ok=true;for(let d=2;d*d<=p;d++)if(p%d===0){ok=false;break;}if(ok)small.push(BigInt(p));}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function pow(a,e,m){let z=1n;for(;e;e=Math.floor(e/2)){if(e%2)z=z*a%m;a=a*a%m;}return z;}
 for(let a of [2,3]){const b=BigInt(5-a),phi=[0n];
  for(let n=1;n<=root;n++){
   let val=BigInt(a)**BigInt(n)-1n;
   for(let d=1;d*d<=n;d++)if(n%d===0){if(d<n)val/=phi[d];if(n/d!==d && n/d<n)val/=phi[n/d];}
   phi[n]=val;
   const lo=a===2?Math.max(n,39):Math.max(n+1,62),hi=Math.floor(B/n);
   if(n<(a===2?62:39)||lo>hi)continue;
   let M=val;for(const p of small)while(M%p===0n)M/=p;
   if(M<=Y){record.push([a,n,lo,hi,"direct",String(M)]);continue;}
   let y=pow(b,lo,M),rowMax=0n;
   for(let start=lo;start<=hi;start+=blockSize){
    let z=1n,seed=y;const end=Math.min(hi,start+blockSize-1);
    for(let t=start;t<=end;t++){z=z*(y-1n)%M;y=y*b%M;}examined+=end-start+1;
    let v=gcd(M,z);if(v<0n)v=-v;
    if(v>Y){
      for(let t=start;t<=end;t++){let g=gcd(M,seed-1n);if(g<0n)g=-g;if(g>Y)throw Error("large common cofactor at "+[a,n,t,String(g)]);if(g>rowMax)rowMax=g;seed=seed*b%M;individual++;}
    }else if(v>rowMax)rowMax=v;
   }
   if(rowMax>largest)largest=rowMax;
   record.push([a,n,lo,hi,"gcd",String(rowMax)]);
  }
 }
 return {B,Y:String(Y),block_size:blockSize,sieve_prime_limit:1000,rows:record.length,examined,individual,largest:String(largest),record};
}

assert.equal(cert.B,10000000);
assert.equal(cert.Y,registered.Y);
assert.equal(cert.sieve_prime_limit,1000);
assert(2n**61n-1n <= BigInt(cert.Y) && 3n**38n-1n <= BigInt(cert.Y));
const received=areaFloor(cert.B,BigInt(cert.Y),cert.block_size);
const digest=createHash("sha256");
for(const row of received.record)digest.update(row.join(" ")+"\n");
delete received.record;
received.digest=digest.digest("hex");
const [n,d]=registered.missed_lower.map(BigInt);
received.required_prime_count=Number((n*BigInt(cert.B+1)+d-1n)/d);
assert.deepEqual(received,cert);
console.log("All",cert.rows,"cyclotomic rows and",cert.examined,
  "opposite-order powers exclude a prime above 2^61 at order product at most",cert.B);
console.log("Any complete registered rectangle cover needs at least",cert.required_prime_count,
  "distinct primes larger than 2^61.");
