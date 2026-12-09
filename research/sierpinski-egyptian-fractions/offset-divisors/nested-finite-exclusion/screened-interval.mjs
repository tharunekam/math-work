import {readFileSync} from 'node:fs';
// canonicalSurvivors is the immutable W31 enumerator at 68d88e2902a7cfe060322eea8883c9069d03785c.
function canonicalSurvivors(parentSource, bound, exclusiveLower, wheelPrimes=[19,23,29,43,47]) {
  const stride = 278460n;
  const moduli = parentSource.slice(parentSource.lastIndexOf('def H2 : Prop :='))
    .match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s);
  if (!moduli || bound < 1n) throw Error('Canonical H2 mask list or bound missing');
  const kLast = Number((bound-1n)/stride);
  if (!Number.isSafeInteger(kLast)) throw Error('Index exceeds exact integer arithmetic');
  const tests = Array.from(moduli[0].matchAll(/\((\d+),(\d+)\)/g), row => {
    const q = Number(row[1]), m = BigInt(row[2]);
    const allowed = Uint8Array.from({length:q}, (_,k) =>
      Number((m >> ((stride*BigInt(k)+1n)%BigInt(q))) & 1n));
    return {q,allowed,hits:allowed.reduce((a,b)=>a+b,0)};
  });
  if(tests.length!==25 || new Set(tests.map(e=>e.q)).size!==25) throw Error('Unexpected extended mask list');
  let wheel=[0], period=1;
  for(const q of wheelPrimes) {
    const {allowed}=tests.find(t=>t.q===q), next=[];
    for(const r of wheel) for(let a=r;a<period*q;a+=period) if(allowed[a%q]) next.push(a);
    wheel=next; period*=q;
  }
  const tail=tests.filter(t=>!wheelPrimes.includes(t.q)).sort((a,b)=>a.hits/a.q-b.hits/b.q);
  const firstBand = Math.floor(Number(exclusiveLower/stride)/period);
  const bands=Math.floor(kLast/period)-firstBand+1, cap=(1n<<BigInt(bands))-1n;
  // For a fixed wheel residue r, bit t represents k=r+(firstBand+t)*period.
  // Each remaining congruence has period q in t. Repeat its q-bit block exactly.
  for(const test of tail) {
    const {q,allowed}=test, copies=Math.ceil(bands/q);
    const rep=((1n<<BigInt(copies*q))-1n)/((1n<<BigInt(q))-1n);
    test.band=Array.from({length:q},(_,r)=>{
      let pattern=0n;
      for(let t=0;t<q;t++) if(allowed[(r+(period%q)*t)%q]) pattern|=1n<<BigInt(t);
      return pattern*rep & cap;
    });
  }
  const indices=[];
  for(const r of wheel) {
    let bits=cap;
    for(const rule of tail) {
      bits &= rule.band[(r+(firstBand%rule.q)*(period%rule.q))%rule.q];
      if(bits===0n) break;
    }
    while(bits!==0n) {
      const low=bits&(-bits), bit=low.toString(2).length-1;
      const k=r+period*(firstBand+bit);
      if(k<=kLast && stride*BigInt(k)+1n>exclusiveLower) indices.push(k);
      bits^=low;
    }
  }
  indices.sort((a,b)=>a-b);
  for(let i=1;i<indices.length;i++) if(indices[i]<=indices[i-1]) throw Error('Overlapping wheel rows');
  return {indices,metadata:{bound:String(bound),stride:String(stride),indicesInFullInterval:kLast+1,canonicalMasks:tests.length,wheelPrimes,period,wheelResidues:wheel.length,bands,survivors:indices.length}};
}
/** Sound one-prime witnesses for failure of the exact registered residual hypotheses, indexed by p mod q. */
function primeRules(limit) {
 const sieve=new Uint8Array(limit+1),out=[];
 const mod=(v,q)=>(v%q+q)%q;
 for(let q=2;q<=limit;q++)if(!sieve[q]){
  if(q*q<=limit)for(let t=q*q;t<=limit;t+=q)sieve[t]=1;
  if(278460%q===0)continue;
  const bad=new Uint8Array(q);
  bad[0]=1;
  if(q%4===3)bad[mod(-4,q)]=2;
  if(q%9!==1)bad[mod(-9,q)]=3;
  if(q%14!==1)bad[mod(-14,q)]=4;
  if(q%5!==1){
   bad[q-1]=5;bad[mod(-5,q)]=6;
   for(let r=0;r<q;r++)if((r*r+5)%q===0)bad[r]=7;
  }
  if(q%5===4){
    const M=(q+1)/5;
    for(let s=1;s*s<=M;s++)if(M%s===0){
      bad[mod(-5*s,q)]=8;
      bad[mod(-5*(M/s),q)]=8;
    }
  }
  const freq=bad.reduce((a,x)=>a+(x>0),0)/q;
  out.push({q,bad,freq,stride:278460%q});
 }
 return out.sort((a,b)=>b.freq-a.freq||a.q-b.q);
}
function filterIndices(indices,rules){
 const stats=Array(9).fill(0),survive=[];
 for(const k of indices){
  let rejected=0;
  for(const {q,bad,stride} of rules){
    const tag=bad[(stride*(k%q)+1)%q];
    if(tag){++stats[tag];rejected=1;break;}
  }
  if(!rejected)survive.push(k);
 }
 return {survive,counts:stats};
}

/** Sound one-prime witnesses for failure of the exact registered residual hypotheses, indexed by p mod q. */
function primeRulesComplement(limit) {
 const sieve=new Uint8Array(limit+1),out=[];
 const mod=(v,q)=>(v%q+q)%q;
 for(let q=2;q<=limit;q++)if(!sieve[q]){
  if(q*q<=limit)for(let t=q*q;t<=limit;t+=q)sieve[t]=1;
  if(278460%q===0)continue;
  const bad=new Uint8Array(q);
  bad[0]=1;
  if(q%4===3)bad[mod(-4,q)]=2;
  if(q%9!==1)bad[mod(-9,q)]=3;
  if(q%14!==1)bad[mod(-14,q)]=4;
  if(q%5!==1){
   bad[q-1]=5;bad[mod(-5,q)]=6;
   for(let r=0;r<q;r++)if((r*r+5)%q===0)bad[r]=7;
  }
  if(q%5===4){
    const M=(q+1)/5;
    for(let s=1;s*s<=M;s++)if(M%s===0){
      bad[mod(-5*s,q)]=8;
      bad[mod(-5*(M/s),q)]=8;
    }
  }
  const plus=q+1;
  for(let h=1;h*h<=plus;++h)if(plus%h===0){
    const other=plus/h;
    if(h%5===4)bad[mod(-h,q)]=9;
    if(other%5===4)bad[mod(-other,q)]=9;
  }
  const freq=bad.reduce((a,x)=>a+(x>0),0)/q;
  out.push({q,bad,freq,stride:278460%q});
 }
 return out.sort((a,b)=>b.freq-a.freq||a.q-b.q);
}

function powmod(a,e,n) {
  let v=1n;
  for (a%=n;e>0n;e>>=1n,a=a*a%n) if (e&1n) v=v*a%n;
  return v;
}
function isPrime(n) {
  if (n>=2n**64n) throw Error('outside 64-bit deterministic range');
  if(n<2n) return false;
  if(n%2n===0n) return n===2n;
  let e=n-1n,h=0;
  while((e&1n)===0n){e>>=1n;++h;}
  for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
    if(a%n===0n) continue;
    let z=powmod(a,e,n);
    if(z===1n||z===n-1n) continue;
    for(let i=1;i<h&&z!==n-1n;i++) z=z*z%n;
    if(z!==n-1n) return false;
  }
  return true;
}

function gcdBig(a,b){while(b){const r=a%b;a=b;b=r;}return a<0n?-a:a;}
function absBig(n){return n<0n?-n:n;}
function rho(n) {
 for(const small of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n])if(n%small===0n)return small;
 for(let c=1n;;++c){
  let y=2n,x=0n,ys=0n,g=1n,r=1;
  const f=v=>(v*v+c)%n;
  while(g===1n&&r<=1048576){
   x=y;for(let j=0;j<r;j++)y=f(y);
   for(let k=0;k<r&&g===1n;k+=64){
    ys=y;let prod=1n;
    for(let j=0;j<Math.min(64,r-k);j++){y=f(y);prod=prod*absBig(x-y)%n}
    g=gcdBig(prod,n);
   }
   r*=2;
  }
  if(g===n){for(let j=0;j<1048576&&g===n;j++){ys=f(ys);const z=gcdBig(absBig(x-ys),n);if(z!==1n)g=z;}}
  if(g>1n&&g<n)return g;
 }
}
function findBad(n,mod,good) {
 if(good===undefined)good=1n;
 if(n===1n)return null;
 if(n%mod!==good)return n;
 if(isPrime(n))return null;
 const d=rho(n); return findBad(d,mod,good)||findBad(n/d,mod,good);
}
function linearWitness(p) {
 for(const [name,N,m] of [['four',(p+4n)/5n,4n],['nine',(p+9n)/10n,9n],['fourteen',(p+14n)/15n,14n],['plusOne',(p+1n)/2n,5n],['plusFive',(p+5n)/6n,5n]]){
  const d=findBad(N,m);
  if(d!==null) {
    if(N%d!==0n)throw Error('linear factor');
    if(name==='four'&&d%4n!==3n)throw Error('even witness');
    return [name,d.toString()];
  }
 }
 return null;
}

function findNested(k, S=1500,T=1500) {
 for(let s=1;s<=S;++s) for(let t=1;t<=T;++t) {
    const d=5*s*t-1, rem=((278460%d)*(k%d)+1)%d;
    if((s*rem+1)%d===0){const p=278460n*BigInt(k)+1n;if((BigInt(s)*p+1n)%BigInt(d))throw Error('nested row');return [s,d,'plusOne'];}
 }
 return null;
}

export function screenInterval(parent,lo,hi) {
 const {indices}=canonicalSurvivors(parent,hi,lo);
 const first=filterIndices(indices,primeRules(3000));
 const primes=first.survive.filter(k=>isPrime(278460n*BigInt(k)+1n));
 const extra=filterIndices(primes,primeRulesComplement(3000));
 const fallback=[],linearCounts={};
 for(const k of extra.survive){const w=linearWitness(278460n*BigInt(k)+1n);if(w)linearCounts[w[0]]=(linearCounts[w[0]]||0)+1;else fallback.push(k);}
 const last=fallback.map(k=>[k,findNested(k,250,250)||findNested(k,2000,2000)]);
 return {lo:String(lo),hi:String(hi),canonical:indices.length,initialCounts:first.counts,
   afterFirst:first.survive.length,afterPrimality:primes.length,afterComplement:extra.survive.length,
   linearCounts,afterLinear:fallback.length,explicit:last,uncovered:last.filter(x=>!x[1]).map(x=>x[0])};
}

if(process.argv[1]?.endsWith('screened-interval.mjs')) {
 const [path,lo='1000000000000000000',hi='1100000000000000000']=process.argv.slice(2);
 console.log(JSON.stringify(screenInterval(readFileSync(path,'utf8'),BigInt(lo),BigInt(hi)),null,2));
}
