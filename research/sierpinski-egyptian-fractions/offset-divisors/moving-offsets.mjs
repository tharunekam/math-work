const D = 278460;
const masks = [[11,"1594"],[19,"7558"],[23,"4178"],[29,"6588774"],[31,"1916651182"],[37,"12048781294"],[41,"1867241186814"],[43,"340798646"],[47,"18835637523434"],[53,"1235138021096878"],[59,"2323434605418366"],[61,"2273613226524528638"],[67,"3660145826484698782"],[71,"1904538357533391683582"],[73,"801827491959699061758"],[79,"90262783041439694060286"],[83,"1257535800131598351022014"],[89,"46407209737292398989844478"],[97,"13273208295288282532824480766"],[101,"2182831581441917915888233737982"],[103,"216860567636961622674791858174"],[107,"1534246092520493449164376367102"],[109,"131160268505048864256579317530622"],[113,"2086600993532990144149029168045694"],[127,"4624538610445492180189527913733283838"]].map(([m,bits]) => [BigInt(m),BigInt(bits)]);

function primesThrough(n) {
  const sieve = new Uint8Array(n+1);
  const list = [];
  for (let p=2;p<=n;++p) {
    if (sieve[p]) continue;
    list.push(p);
    for (let j=p*p;j<=n;j+=p) sieve[j]=1;
  }
  return list;
}

const primes = primesThrough(Math.ceil(Math.sqrt(3*D*(2*D/5)))+4);
const cache = new Map();

function divisors(n) {
  if (cache.has(n)) return cache.get(n);
  const out=[1];
  let value=n;
  for (const p of primes) {
    if (p*p>value) break;
    if (value%p) continue;
    const initial=out.length;
    let power=1;
    while (value%p===0) {
      value/=p;
      power*=p;
      for(let i=0;i<initial;++i) out.push(out[i]*power);
    }
  }
  if (value!==1) {
    const initial=out.length;
    for(let i=0;i<initial;++i) out.push(out[i]*value);
  }
  out.sort((a,b)=>a-b);
  if(n<2000000) cache.set(n,out);
  return out;
}

const knownPrime=new Map();
function isPrime(n) {
  if(n<2) return false;
  if(knownPrime.has(n)) return knownPrime.get(n);
  let yes=true;
  for(const p of primes) {
    if(p*p>n) break;
    if(n%p===0) { yes=false; break; }
  }
  knownPrime.set(n,yes);
  return yes;
}

function analyzeMoving() {
  const all=new Map(), summary=[], union=new Set();
  for(const s of divisors(D).filter(d=>d%5===0)) {
    const C=(D+s)/5, t=1+D/s;
    const sums=new Map(), shifts=new Set();
    const ds=divisors(C);
    for(const a of ds) for(const b of ds) for(const w of [1,t]) {
      // The two kinds of mixed factors correspond to q multiplying b or a.
      for(const [z,kind] of [[a+w*b,0],[s*a+w*b,1],[a+s*w*b,2]]) {
        if(!sums.has(z)) sums.set(z,[a,b,w,kind]);
      }
    }
    let candidateDivisors=0;
    for(const [z,record] of sums) {
      union.add(z);
      for(const m of divisors(z)) {
        if((m+1)%s) continue;
        const q=(m+1)/s;
        if(!isPrime(q)) continue;
        ++candidateDivisors;
        shifts.add(q);
        const [a,b,w,kind]=record;
        const ua=a*(kind===2?q:1), vb=b*(kind===1?q:1);
        const x=BigInt(C)*BigInt(q), p=BigInt(D)*BigInt(q)+1n, mod=BigInt(m);
        if(5n*x-p!==mod || !(p<5n*x&&5n*x<=3n*p) || x%BigInt(ua) || x%BigInt(vb) ||
           (BigInt(ua)+(w===1?1n:p)*BigInt(vb))%mod) throw Error("Literal witness failed");
        if(!all.has(q)) all.set(q,{s,m,a:ua,b:vb,weighted:w!==1});
      }
    }
    summary.push({s,C,t,distinct_sums:sums.size,candidate_divisors:candidateDivisors,
      successful_prime_indices:shifts.size,largest:Math.max(0,...shifts)});
  }
  const results=[...all].sort((a,b)=>a[0]-b[0]).map(([q,witness])=>{
    const p=BigInt(D)*BigInt(q)+1n;
    const failed=masks.find(([mod,bits])=>((bits>>(p%mod))&1n)===0n);
    return {q,p:String(p),witness,first_failed_registered_modulus:failed?Number(failed[0]):null};
  });
  return {coefficient:D,source_of_25_masks:"2150a04f5e8de94335121fa6b1e97b2f2e2515d3",scale_count:summary.length,
    distinct_numerators:union.size,per_scale_factorizations:summary.reduce((a,x)=>a+x.distinct_sums,0),
    accepted_enumerated_divisors:summary.reduce((a,x)=>a+x.candidate_divisors,0),
    successful_prime_indices:results.length,largest_prime_index:results.at(-1).q,
    passing_all_registered_masks:results.filter(x=>x.first_failed_registered_modulus===null),scales:summary,results};
}

console.log(JSON.stringify(analyzeMoving(),null,2));
