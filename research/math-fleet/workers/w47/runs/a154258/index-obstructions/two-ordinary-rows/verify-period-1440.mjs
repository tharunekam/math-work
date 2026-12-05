import {readFileSync} from "node:fs";
import assert from "node:assert/strict";

function solvePeriod(parity,rows,T,primes,k) {
 const F=[0n,1n];while(F.length<=T||F.length<=Math.max(...rows))F.push(F.at(-1)+F.at(-2));
 const E=new Set(),tests=[];primes=primes.map(BigInt);
 for(const s of rows)for(let t=0;t<T;t++){const h=F[s]+F[t]**2n;if(Number(h%2n)===parity||!((F[s]|F[t])&1n))continue;let r=primes.map(p=>h%p),key=r.join(",");if(!E.has(key)){E.add(key);tests.push(r)}}
 const groups=primes.map((p,j)=>{const bins=new Map;for(let i=0;i<tests.length;i++){let r=tests[i][j];bins.set(r,(bins.get(r)??0n)|(1n<<BigInt(i)))}return {p,bins:[...bins.entries()]}});
 const pc=x=>{let n=0;while(x){n++;x&=x-1n}return n};let nodes=0,capStops=0;
 function rec(m,available,left){
  nodes++;if(!m)return [];if(!left||!available.length)return null;
  const n=pc(m),g=available.map(o=>{const bins=o.bins.map(([r,z])=>[r,z&m,pc(z&m)]).filter(x=>x[2]).sort((a,b)=>b[2]-a[2]);return{o,bins,cap:bins[0]?.[2]??0}}).filter(v=>v.cap).sort((a,b)=>b.cap-a.cap);
  const total=g.slice(0,left).reduce((a,b)=>a+b.cap,0);
  if(total<n){capStops++;return null}
  const h=g[0],rest=g.slice(1).map(q=>q.o),other=g.slice(1,left).reduce((a,b)=>a+b.cap,0);
  for(const [r,z,c]of h.bins){if(c+other<n)break;const sub=rec(m&~z,rest,left-1);if(sub)return[[String(h.o.p),String(r)],...sub]}
  if(total-h.cap+(g[left]?.cap??0)<n)return null;
  return rec(m,rest,left);
 }
 const proof=rec((1n<<BigInt(tests.length))-1n,groups,k);
 return {T,rows,parity,k,primes:primes.length,distinct_profiles:tests.length,nodes,capStops,model:proof,possible:proof!==null};
}

const data=JSON.parse(readFileSync(new URL("period-1440-three-rows.json",import.meta.url),"utf8"));
const F=[0n,1n];
while(F.length<=1441)F.push(F.at(-1)+F.at(-2));
const gcd=(a,b)=>b?gcd(b,a%b):a;
const N=gcd(F[1440],F[1441]-1n);
assert.equal(N,BigInt(data.common_state_divisor));
const factors=data.prime_factors_with_multiplicity.map(BigInt);
assert.equal(factors.reduce((a,b)=>a*b,1n),N);
function pow(a,k,n){
  let value=1n;
  while(k){if(k&1n)value=value*a%n;a=a*a%n;k>>=1n}
  return value;
}
function prime64(p){
  assert(p>=2n&&p<2n**64n);
  if(!(p&1n))return p===2n;
  let d=p-1n,s=0;
  while(!(d&1n)){d>>=1n;s++}
  return [2n,325n,9375n,28178n,450775n,9780504n,1795265022n].every(w=>{
    if(w%p===0n)return true;
    let z=pow(w,d,p);
    if(z===1n||z===p-1n)return true;
    for(let i=1;i<s;i++){z=z*z%p;if(z===p-1n)return true}
    return false;
  });
}
const big=data.large_prime_certificate,n=BigInt(big.n);
let known=1n;
for(const {q,e,a}of big.parts){
  assert(prime64(BigInt(q)));
  assert.equal(pow(BigInt(a),n-1n,n),1n);
  assert.equal(gcd((pow(BigInt(a),(n-1n)/BigInt(q),n)-1n+n)%n,n),1n);
  known*=BigInt(q)**BigInt(e);
}
assert(known*known>n);
assert.equal(known*BigInt(big.cofactor),n-1n);
for(const p of factors)assert(p===n||prime64(p));
const primes=[...new Set(factors)].filter(p=>p!==2n).sort((a,b)=>a<b?-1:1);
const result=solvePeriod(1,[2,4,5],1440,primes,10);
assert.deepEqual(result,data.complete_search);
assert.equal(result.possible,false);
console.log("Every odd progression on at most ten of the 30 exact characteristic primes through joint period 1440 has a coprime three-row shift.");
console.log(JSON.stringify(result));
