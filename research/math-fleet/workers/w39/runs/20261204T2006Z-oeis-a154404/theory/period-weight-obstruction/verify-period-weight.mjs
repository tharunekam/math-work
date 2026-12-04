/*
Fixed-wheel digit-weight obstruction for the Hou-Zeng problem.
Run with Node 18 or newer: node verify-period-weight.mjs period-weight-certificate.json

The fixed assignment is the exact Git blob checked below. For each odd prime q
put w(q)=log(2q/(q+1))/log(q). Among fresh odd primes at most 100,000,000,
this audit permits every q whose Pisano period divided by its gcd with 10,080
is 1, 2, 3, 5, 7, 11, 13 or 17, each assigned any residue modulo q.

Give s0=3i the integer mass in the certificate, and average s=s0+10080 h
with h uniform modulo 510510. The expectation of the old weight is fixed.
For a fresh prime of conditional period k, the average contribution from a
chosen residue is bounded by its largest weighted bucket divided by k
and by total mass. Summing these independent upper bounds bounds the true
minimum over all even-Fibonacci cells for every simultaneous assignment.
The final numerator is strictly less than its denominator.

The sieve enumerates every odd prime up to the bound. For q not 2 or 5,
diagonalize the Fibonacci matrix over F_q or F_(q^2). Its roots alpha,beta
have product -1; if they split they are (q-1)-th roots of unity and otherwise
Frobenius swaps them, giving alpha^(q+1)=beta^(q+1)=-1. The Pisano period
therefore divides q-1 or 2(q+1), respectively. Quadratic reciprocity for 5
distinguishes the cases. The special prime 5 has period 20. Any permitted
period divides lcm(k)*10080; testing that gcd and stripping all its prime
factors gives the exact period via the initial Fibonacci state. If d<=32,
a returning state would imply q divides F_d <= F_32 = 2178309.
Integer modular multiplication is split into limbs whenever needed.

All histograms contain integer masses below 2^52. The logarithm proposes a
weight numerator rounded upwards on a 1/4096 grid; exact BigInt powers test
the inequality p^u*((p+1)/2)^4096 >= p^4096 before any weight is used.
The output fraction is a rigorous upper bound for the witness-weight
functional, not a statement about actual Catalan-unit intersections, or a
proof or counterexample to the full Hou-Zeng conjecture.
*/
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function enumeratePrimes(bound, basePeriod, multipliers) {
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const common=multipliers.reduce((a,b)=>a/gcd(a,b)*b,1)*basePeriod;
  const bits=new Uint8Array(Math.ceil((bound+1)/16));
  function marked(n){const i=(n-1)/2;return bits[i>>3] & (1<<(i&7));}
  for(let p=3;p*p<=bound;p+=2) if(!marked(p)) {
    for(let n=p*p;n<=bound;n+=2*p) { const i=(n-1)/2;bits[i>>3]|=1<<(i&7); }
  }
  function stateReturns(index,p) {
    function mul(a,b){ if(p<=67108864) return a*b%p; return (a*(b%8192)+8192*((a*Math.floor(b/8192))%p))%p; }
    let a=0,b=1;
    for(let j=31-Math.clz32(index);j>=0;j--){
      const c=mul(a,(2*b+p-a)%p),d=(mul(a,a)+mul(b,b))%p;
      if(((index>>>j)&1)===0){a=c;b=d;}else{a=d;b=(c+d)%p;}
    }
    return a===0&&b===1;
  }
  const factors=[];let tmp=common;for(let j=2;j*j<=tmp;j++)if(tmp%j===0){factors.push(j);while(tmp%j===0)tmp/=j;}if(tmp>1)factors.push(tmp);
  const primes=[];for(let p=3;p<=bound;p+=2) if(!marked(p)){
    const upper=p===5?20:([1,4].includes(p%5)?p-1:2*(p+1));
    let d=gcd(upper,common);
    if(d<=32&&p>2178309)continue;
    if(!stateReturns(d,p))continue;
    for(const f of factors)while(d%f===0&&stateReturns(d/f,p))d/=f;
    const k=d/gcd(d,basePeriod);if(multipliers.includes(k))primes.push([p,d,k]);
  }
  return primes;
}

function buildGame(wheel, inventory) {
  const L=10080,M=L/3;
  const originalKeys=new Set(wheel.map(([p])=>p));
  const prior=wheel.map(([prime,residue])=>{
    const q=BigInt(prime),r=BigInt(residue),inc=[];
    let a=0n,b=1n;for(let s=0;s<L;s++){
      if(s%3===0&&a===r)inc.push(s/3);
      [a,b]=[b,(a+b)%q];
    }
    if(a!==0n||b!==1n)throw Error("Old period");
    return {prime,inc};
  });
  const fresh=inventory.filter(([q])=>!originalKeys.has(String(q))).map(([q,d,k])=>{
    const period=new Int32Array(d);let a=0,b=1;for(let i=0;i<d;i++){period[i]=a;[a,b]=[b,(a+b)%q];}
    if(a!==0||b!==1)throw Error("New period");
    const values=new Int32Array(k*M);
    for(let h=0;h<k;h++)for(let i=0;i<M;i++)values[h*M+i]=period[(3*i+L*h)%d];
    const sorted=[...new Set(values)].sort((a,b)=>a-b);
    const ids=new Map(sorted.map((x,i)=>[x,i]));for(let j=0;j<values.length;j++)values[j]=ids.get(values[j]);
    return {prime:String(q),k,ids:values,count:sorted.length};
  });
  return {M,prior,fresh};
}

function verifyBound(game,mass) {
  const {M,prior,fresh}=game,D=4096,K=510510;
  if(mass.length!==M||mass.some(v=>!Number.isSafeInteger(v)||v<0))throw Error("mass");
  const total=mass.reduce((a,b)=>a+b,0);
  if(!(total>0&&17*total<2**52))throw Error("mass out of range");
  function upperWeight(prime){
    const p=BigInt(prime),q=Number(prime);
    let u=Math.ceil(D*Math.log(2*q/(q+1))/Math.log(q));
    const base=((p+1n)/2n)**BigInt(D),right=p**BigInt(D);
    while(p**BigInt(u)*base<right)u++;
    return BigInt(u);
  }
  let numerator=0n;
  for(const {prime,inc} of prior){
    const sum=inc.reduce((a,i)=>a+mass[i],0);
    numerator+=upperWeight(prime)*BigInt(K)*BigInt(sum);
  }
  for(const {prime,k,ids,count} of fresh){
    if(K%k)throw Error("CRT denominator");
    const bins=new Float64Array(count);
    for(let j=0;j<ids.length;j++)bins[ids[j]]+=mass[j%M];
    let largest=0;for(const v of bins)if(v>largest)largest=v;
    numerator+=upperWeight(prime)*BigInt(K/k)*BigInt(largest);
  }
  const denominator=BigInt(total)*BigInt(K)*BigInt(D);
  if(numerator>=denominator)throw Error("the asserted obstruction fails");
  return {numerator:String(numerator),denominator:String(denominator),mass:total,cells:M,oldPrimes:prior.length,freshPrimes:fresh.length};
}

const certificate=JSON.parse(readFileSync(process.argv[2],'utf8'));
const raw=certificate.wheelText;
const gitHash=createHash('sha1').update('blob '+Buffer.byteLength(raw)+'\0').update(raw).digest('hex');
if(gitHash!=='65401e738f337f30de5c25754a6de592b58792ff')throw Error('Original wheel Git blob mismatch');
const wheel=[...raw.matchAll(/"(\d+)"\s*:\s*(\d+)/g)].map(v=>[v[1],v[2]]);
const inventory=enumeratePrimes(100_000_000,10080,[1,2,3,5,7,11,13,17]);
const game=buildGame(wheel,inventory);
const computed=verifyBound(game,certificate.mass);
for(const [k,v] of Object.entries(computed))if(certificate.expected[k]!==v)throw Error('Result mismatch for '+k);
console.log(JSON.stringify(computed));
