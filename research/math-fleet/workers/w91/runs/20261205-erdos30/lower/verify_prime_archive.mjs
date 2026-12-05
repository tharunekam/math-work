import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";

function auditPrimeArchive(primes, rows) {
  if (primes.length !== 49365 || rows.length !== primes.length)
    throw Error("wrong residual list size");
  const smallPrimes = [];
  for (let i=2; i*i <= primes[primes.length-1]+1; ++i) {
    if (smallPrimes.every(x => i%x !== 0)) smallPrimes.push(i);
  }
  function factor(n) {
    const factors=[];
    for (const f of smallPrimes) {
      if (f*f > n) break;
      if (n%f === 0) {
        factors.push(f);
        while(n%f === 0) n/=f;
      }
    }
    if(n>1) factors.push(n);
    return factors;
  }
  const direct=[];
  let maxOrderChecks=0, exclusionTests=0;
  for (let index=0; index<rows.length; ++index) {
    const [p,t,n,gap]=rows[index];
    if (p!==primes[index] || ![p,t,n,gap].every(Number.isSafeInteger)
        || (index>0 && p<=primes[index-1]) || t<0 || t>=p || n<=0 || n>=p)
      throw Error("invalid input at index "+index);
    const ps=factor(p);
    if(ps.length!==1 || ps[0]!==p) throw Error("composite input "+p);
    const mod=x=>{const r=x%p;return r<0?r+p:r};
    // The largest sum of two products here is below 2^50.
    const mult=(a,b)=>[
      mod(a[0]*b[0]+a[1]*b[2]), mod(a[0]*b[1]+a[1]*b[3]),
      mod(a[2]*b[0]+a[3]*b[2]), mod(a[2]*b[1]+a[3]*b[3])
    ];
    const I=[1,0,0,1], C=[0,mod(-n),1,t], M=p*p-1;
    const powers=[C];
    for(let i=2;i<=M;i*=2) powers.push(mult(powers.at(-1),powers.at(-1)));
    const isIdentity=k=>{
      let a=I;
      for(let i=0;k>0;i++,k=Math.floor(k/2)) if(k%2) a=mult(a,powers[i]);
      return a.every((z,i)=>z===I[i]);
    };
    if (!isIdentity(M)) throw Error("wrong full order at p="+p);
    const divisors=[...new Set([...factor(p-1),...factor(p+1)])];
    maxOrderChecks=Math.max(maxOrderChecks,divisors.length);
    exclusionTests+=divisors.length;
    for(const l of divisors) if(isIdentity(M/l)) throw Error("nonprimitive p="+p);
    if(gap===0) {
      if(mod(n*mod(t*t)-n*n-n-t)!==0 || mod(t*mod(t*t)-5*n*t+n+n*n)===0)
        throw Error("failed quartic or cubic at p="+p);
    } else {
      if(p!==7) throw Error("unexpected direct-gap case");
      let a=I, marks=[];
      for(let i=0;i<M;i++) {
        if(mod(a[0]+a[3])===1) marks.push(i);
        a=mult(a,C);
      }
      const actual=Math.max(...marks.map((x,i)=>(marks[i+1]??marks[0]+M)-x-1));
      if(marks.length!==p || gap!==actual || gap<2*p+2)
        throw Error("incorrect cyclic Bose arc at p="+p);
      direct.push([p,t,n,gap]);
    }
  }
  return {verified:rows.length,quartic:rows.length-direct.length,direct_gap:direct,
    minimum:primes[0],maximum:primes[primes.length-1],
    full_order_tests:rows.length,prime_divisor_exclusion_tests:exclusionTests,
    max_distinct_prime_divisors:maxOrderChecks};
}

const [primeFile,archiveFile]=process.argv.slice(2);
if(!primeFile || !archiveFile) {
  throw Error("Usage: node verify_prime_archive.mjs quartic-residual-primes.txt quartic-prime-certificates.json");
}
const sha256=bytes=>createHash("sha256").update(bytes).digest("hex");
const input=readFileSync(primeFile), archive=readFileSync(archiveFile);
if(sha256(input)!=="e8fad4b07035c0ac5e150a69c4496d19548a2cd9f473c6351785c5b5faf54c48" ||
   sha256(archive)!=="72f8c40943d35de4ef953ddf359a4bc1537956e5f21522383a6c394e6d9090b7")
  throw Error("Unexpected input or archive digest");
const primes=input.toString().trim().split(/\s+/).map(Number);
const rows=JSON.parse(archive);
const expected=[
  "7f46264a0d886d7b6a79e28756fe3f2b01a5a57dfd138b659119f1ce8ec08d41",
  "3a4f3f2e3f4305cb9f8f1ecfc9a8d10c49f6979eaec33d2ee10d80405a1712e7",
  "ae6a9c5ed1aabb2f7cb2a7f27b70ef3b49b5b22319a5b1542d1851774bb75d5a",
  "0e43c8fa2111b362198c7ac13c4e031a65447bf35c0767c4db8575b5ab133b99",
  "ad0b2fd8801a5290589054bb3cce51dcc36e244b938eddeb2e832d0def0163b0",
  "36e2db146393c449332e4aaf3a3a79d5f97a57ab6d72fd6aef2d026aab891777",
  "cccb2e47fe758354e968387d1acb23426ddf4de1c759e45373bf1916749ba039",
  "9ea1f56866640feb2aef427ca8d2d6ba8421a9c5e66f671e11d193b053add769"
];
for(let j=0;j<8;j++) {
  const sample=rows.filter((_,i)=>i%8===j);
  if(sha256(JSON.stringify(sample)+"\n")!==expected[j]) throw Error("Bad hosted shard "+j);
}
console.log(JSON.stringify({...auditPrimeArchive(primes,rows),
  raw_sha256:sha256(archive),verified_hosted_shards:8},null,2));
