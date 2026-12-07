/**
 * Exclude primitive abundant odd numbers with ten distinct prime factors,
 * 5 absent, v_3 >= 3, and a prescribed small positive excess.
 * Run Node with no dependencies: node unitary-profile.mjs [excess ...]
 */
import assert from "node:assert/strict";

const LIMIT = 10n ** 21n;
const EXCESSES = [2,6,14,18,22,26,34,38,42,46,54,58,62];
const OUTPUT_LIMIT = 500000;
const PRODUCT_LIMIT = 75000;

function sieve(limit) {
  const composite = new Uint8Array(limit+1), primes = [];
  for (let p=2; p<=limit; p++) {
    if (composite[p]) continue;
    primes.push(p);
    for (let j=p*p; j<=limit; j+=p) composite[j]=1;
  }
  return primes;
}
const primes=sieve(OUTPUT_LIMIT);
const byThree=[[],primes.filter(p=>p%3===1),primes.filter(p=>p%3===2)];

function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}
function inv(a,m) {
  let x=0n,y=1n,r=m,s=a%m;
  while(s) {
    const q=r/s;
    [r,s]=[s,r-q*s];
    [x,y]=[y,x-q*y];
  }
  assert.equal(r,1n);
  return (x%m+m)%m;
}
const power=(p,a)=>BigInt(p)**BigInt(a);
const sigma=(p,a)=>(power(p,a+1)-1n)/BigInt(p-1);
function v3(n) {
  let a=0;
  while(n%3===0) { n/=3; a++; }
  return a;
}
function smallSum(fixed,e,squareSeven=false) {
  const ds=new Set([1,3,9,27]);
  if(squareSeven) ds.add(49);
  for(const p of fixed) for(const d of [p,3*p,9*p]) ds.add(d);
  let sums=1n;
  for(const d of ds) if(d<=e) sums|=sums<<BigInt(d);
  return Boolean((sums>>BigInt(e))&1n);
}

// Replace larger primes independently in their two residue classes modulo 3.
// The product decreases; the upper bound on the abundancy ratio increases.
function* supportProfiles(e) {
  const small=primes.filter(p=>p>=7&&p<=e);
  const large=[[],...([1,2].map(r=>byThree[r].filter(p=>p>e&&p>=7)))];
  const allowance=e%3?0:e%9?1:e%27?2:9;
  for(let mask=0; mask<2**small.length; mask++) {
    const fixed=small.filter((_,i)=>(mask>>i)&1);
    const left=9-fixed.length;
    if(left<0||smallSum(fixed,e)) continue;
    for(let j=0; j<=left; j++) {
      const slots=fixed.concat(large[1].slice(0,left-j),large[2].slice(0,j))
                       .sort((a,b)=>a-b);
      const twos=slots.filter(p=>p%3===2);
      let floor=27n, numerator=3n, denominator=2n;
      for(const p of slots) {
        floor*=BigInt(p); numerator*=BigInt(p); denominator*=BigInt(p-1);
      }
      for(const p of twos.slice(0,Math.max(0,twos.length-allowance))) floor*=BigInt(p);
      if(floor<LIMIT&&numerator>2n*denominator) yield {fixed,slots,j};
    }
  }
}

function smallGeometric(p,a,m) {
  let n=1,s=1;
  p%=m;
  for(let j=0;j<a;j++) { n=n*p%m; s=(s*p+1)%m; }
  return [n,s];
}
// The 3-primary test only needs sigma because 3^a divides the candidate.
// The 2-primary test keeps both the product and its divisor sum.
function modularProfile(fixed,type,A,e) {
  const m=3**Math.min(A[0],5);
  let values=new Set([1]);
  for(let i=0;i<A.length;i++) {
    const local=new Set();
    if(fixed[i]) local.add(smallGeometric(fixed[i],A[i],m)[1]);
    else for(let r=type[i]; r<m; r+=3) local.add(smallGeometric(r,A[i],m)[1]);
    const next=new Set();
    for(const s of values) for(const t of local) next.add(s*t%m);
    values=next;
  }
  if(!values.has(e%m)) return false;
  const h=64;
  let pairs=new Set([h+1]);
  for(let i=0;i<A.length;i++) {
    const local=new Set();
    const push=r=>{const [n,s]=smallGeometric(r,A[i],h);local.add(n*h+s);};
    if(fixed[i]) push(fixed[i]);
    else for(let r=1;r<h;r+=2) push(r);
    const next=new Set();
    for(const u of pairs) for(const v of local) {
      const product=Math.floor(u/h)*Math.floor(v/h)%h;
      next.add(product*h+(u%h)*(v%h)%h);
    }
    pairs=next;
  }
  return [...pairs].some(x=>(x%h-2*Math.floor(x/h)-e)%h===0);
}

function* exponentProfiles(profile,e) {
  const P=[3,...profile.slots], known=new Set([3,...profile.fixed]);
  const type=P.map(p=>p%3), fixed=P.map(p=>known.has(p)?p:0);
  const T=[1n],B=[1n];
  for(const p of P.slice().reverse()) {
    T.unshift(T[0]*BigInt(p));B.unshift(B[0]*BigInt(p-1));
  }
  const ve=v3(e);
  function* visit(i,n,s,f,fs,v,A) {
    if(n*T[i]>=LIMIT || s*T[i]<=2n*n*B[i]) return;
    if(i===P.length) {
      if(modularProfile(fixed,type,A,e)) yield {profile,A,fixed,type};
      return;
    }
    const p=P[i];
    for(let a=i===0?3:1; n*power(p,a)*T[i+1]<LIMIT; a++) {
      let value=v;
      if(i>0) {
        if(type[i]===1) value+=v3(a+1);
        else if(a%2) value+=(fixed[i]?v3(p+1):1)+v3((a+1)/2);
      }
      const a3=i===0?a:A[0];
      if(a3!==ve&&value>Math.min(a3,ve)) continue;
      if(p===7&&a>=2&&smallSum(profile.fixed,e,true)) continue;
      const pn=power(p,a), ps=sigma(p,a);
      const nf=f*(fixed[i]?pn:1n), ns=fs*(fixed[i]?ps:1n);
      if(BigInt(e)%gcd(nf,ns)!==0n) continue;
      if(fixed[i]&&nf!==n*pn&&ns>=2n*nf) continue;
      yield* visit(i+1,n*pn,s*ps,nf,ns,value,[...A,a]);
    }
  }
  yield* visit(0,1n,1n,1n,1n,0,[]);
}

// For an unchosen p>e, gcd(p,sigma(X)) must be 1. Check this and the
// necessity that every common divisor of X and sigma(X)*sigma(p^a) divides e.
function compatible(p,a,X,S,E) {
  return E%gcd(X*BigInt(p),S*sigma(p,a))===0n;
}

function completionAllowed(v,i,unknown,type,A,min,n,s,nextPrime) {
  if(v>=nextPrime) return false;
  for(const j of unknown) {
    if(j<i||type[j]!==type[i]||v<=min[j]) continue;
    n=n/power(min[j],A[j])*power(v,A[j]);
    s=s/sigma(min[j],A[j])*sigma(v,A[j]);
  }
  return n<LIMIT&&s>2n*n;
}
function nextKnown(fixed,type,i) {
  for(let j=i+1;j<fixed.length;j++) if(type[j]===type[i]&&fixed[j]) return fixed[j];
  return Infinity;
}

// A true completion supplies a residue in every finite domain below.
// The two halves are multiplied modulo sigma(X)/gcd(2X,sigma(X)).
// Resource caps only disable this particular pruning rule.
function prefixResiduePossible(fixed,type,unknown,A,min,n,s,X,S,E) {
  const d=gcd(2n*X,S);
  if(E%d) return false;
  const M=S/d;
  if(M===1n) return true;
  const target=(M-(E/d)%M)*inv(2n*X/d,M)%M;
  if(gcd(target,M)!==1n) return false;
  const sets=[];
  for(const i of unknown) {
    const h=nextKnown(fixed,type,i);
    const ok=v=>completionAllowed(v,i,unknown,type,A,min,n,s,h);
    let upper=min[i];
    while(ok(upper)&&upper<150002) upper*=2;
    if(upper>150001&&ok(150001)) return true;
    const domain=new Set();
    for(const p of byThree[type[i]]) {
      if(p<min[i]) continue;
      if(p>upper||!ok(p)) break;
      if(compatible(p,A[i],X,S,E)) domain.add(power(p,A[i])%M);
      if(domain.size>PRODUCT_LIMIT) return true;
    }
    if(!domain.size) return false;
    sets.push([...domain]);
  }
  const halves=[[],[]],cost=[1,1];
  sets.sort((a,b)=>b.length-a.length);
  for(const set of sets) {
    const i=Number(cost[1]<cost[0]);
    halves[i].push(set);
    cost[i]*=set.length;
  }
  if(Math.min(...cost)>PRODUCT_LIMIT*2||Math.max(...cost)>PRODUCT_LIMIT*20) return true;
  function multiply(domains) {
    let values=new Set([1n]);
    for(const domain of domains) {
      const next=new Set();
      for(const a of values)for(const b of domain)next.add(a*b%M);
      if(next.size>PRODUCT_LIMIT*2) return null;
      values=next;
    }
    return values;
  }
  let xs=multiply(halves[0]),ys=multiply(halves[1]);
  if(!xs||!ys) return true;
  if(xs.size>ys.size) [xs,ys]=[ys,xs];
  for(const x of xs) if(ys.has(target*inv(x,M)%M)) return true;
  return false;
}

function finalPrime(fixed,type,i,A,X,S,E) {
  if(2n*X<=S||S<E) throw Error("last-prime hypotheses");
  const a=A[i];
  let lo=E+1n, hi=(LIMIT-1n)/X+1n;
  for(let j=0;j<i;j++) if(type[j]===type[i]&&fixed[j]) {
    const next=BigInt(fixed[j])+1n;
    if(next>lo)lo=next;
  }
  const f=nextKnown(fixed,type,i);
  if(Number.isFinite(f)&&BigInt(f)<hi) hi=BigInt(f);
  if(lo>=hi) return null;
  // gap(p)/p^a = 2X-S - S*sum(p^-j, 1<=j<a) - (S-E)*p^-a.
  // It is nondecreasing on the positive interval, so a sign search suffices.
  const gap=p=>2n*X*p**BigInt(a)+E-S*((p**BigInt(a+1)-1n)/(p-1n));
  const top=hi;
  if(a===1) {
    const numerator=S-E, denominator=2n*X-S;
    if(numerator%denominator!==0n) return null;
    const root=numerator/denominator;
    if(root<lo||root>=top) return null;
    lo=root;
  } else while(lo<hi) {
    const mid=(lo+hi)/2n;
    if(gap(mid)<0n)lo=mid+1n;else hi=mid;
  }
  if(lo>=top||gap(lo)!==0n||X*lo**BigInt(a)>=LIMIT||lo%3n!==BigInt(type[i])) return null;
  const p=Number(lo);
  assert(Number.isSafeInteger(p));
  for(let q=2;q*q<=p;q++)if(p%q===0)return null;
  return p;
}

function verifyPattern(pattern,e,stats) {
  const {profile,A,type}=pattern, E=BigInt(e);
  function visit(fixed,depth) {
    stats.nodes++;
    stats.depth=Math.max(stats.depth,depth);
    let X=1n,S=1n;
    const unknown=[];
    for(let i=0;i<fixed.length;i++) {
      if(!fixed[i]) { unknown.push(i); continue; }
      X*=power(fixed[i],A[i]);
      S*=sigma(fixed[i],A[i]);
    }
    if(E%gcd(X,S)!==0n)return;
    if(!unknown.length) {
      if(S===2n*X+E)throw Error("exact unexplained solution: "+fixed.join(","));
      return;
    }
    // X is a proper divisor, hence deficient by primitive abundance.
    if(S>=2n*X)return;
    if(unknown.length===1) {
      stats.terminal++;
      const i=unknown[0],p=finalPrime(fixed,type,i,A,X,S,E);
      if(p!==null)throw Error("unexplained candidate: "+[...fixed,p].join(","));
      return;
    }
    if(!modularProfile(fixed,type,A,e))return;

    // Order among unknown primes need only be preserved inside either
    // residue class. The fixed small primes precede all unknown positions.
    const min=fixed.slice(),prev=[0,e,e];
    for(let i=1;i<min.length;i++) {
      if(profile.fixed.includes(profile.slots[i-1]))continue;
      const t=type[i];
      if(!min[i]) {
        min[i]=byThree[t].find(p=>p>prev[t]&&compatible(p,A[i],X,S,E));
        if(!min[i]) {
          let p=Math.max(prev[t]+1,OUTPUT_LIMIT+1);
          while(p%3!==t)p++;
          min[i]=p;  // A lower bound beyond the sieve is enough here.
        }
      }
      if(min[i]<=prev[t])return;
      prev[t]=min[i];
    }
    const n=min.reduce((v,p,i)=>v*power(p,A[i]),1n);
    const s=min.reduce((v,p,i)=>v*sigma(p,A[i]),1n);
    if(n>=LIMIT||s<=2n*n)return;
    if(!prefixResiduePossible(fixed,type,unknown,A,min,n,s,X,S,E)) {
      stats.residueCuts++;
      return;
    }

    // Choose the smallest completely enumerated prime domain. The order
    // and abundance inequalities are monotone as each lower bound rises.
    let best=null;
    for(const i of unknown) {
      const h=nextKnown(fixed,type,i);
      const allowed=[];
      let complete=false;
      for(const p of byThree[type[i]]) {
        if(p<min[i])continue;
        if(!completionAllowed(p,i,unknown,type,A,min,n,s,h)) {
          complete=true;
          break;
        }
        if(compatible(p,A[i],X,S,E))allowed.push(p);
        if(allowed.length>=(best?best.allowed.length:181))break;
      }
      if(complete&&(!best||allowed.length<best.allowed.length))best={i,allowed};
      if(best?.allowed.length===0)break;
    }
    const descend=(i,p)=>{
      const ff=fixed.slice();
      ff[i]=p;
      visit(ff,depth+1);
    };
    if(best) {
      for(const p of best.allowed)descend(best.i,p);
      return;
    }

    // In this branch choose a globally smallest unassigned prime. Its
    // value raised to the sum of all unassigned exponents fits in LIMIT/X.
    // Its rank is the first unassigned position of its residue class.
    stats.fallback++;
    const totalExponent=unknown.reduce((a,i)=>a+A[i],0);
    let hi=2,lo=2;
    while(X*power(hi,totalExponent)<LIMIT)hi*=2;
    while(lo<hi) {
      const mid=Math.floor((lo+hi)/2);
      if(X*power(mid,totalExponent)<LIMIT)lo=mid+1;else hi=mid;
    }
    assert(lo<=OUTPUT_LIMIT+1,"sieve too short to certify this branch");
    for(const t of [1,2]) {
      const i=unknown.find(j=>type[j]===t);
      if(i===undefined)continue;
      const stop=nextKnown(fixed,type,i);
      for(const p of byThree[t]) {
        if(p>=lo||p>=stop)break;
        if(p<min[i]||!compatible(p,A[i],X,S,E))continue;
        descend(i,p);
      }
    }
  }
  visit(pattern.fixed,0);
}

function runOne(e) {
  assert(EXCESSES.includes(e),"unexpected excess");
  const stats={e,profiles:0,patterns:0,nodes:0,depth:0,terminal:0,residueCuts:0,fallback:0};
  for(const profile of supportProfiles(e)) {
    stats.profiles++;
    for(const pattern of exponentProfiles(profile,e)) {
      stats.patterns++;
      verifyPattern(pattern,e,stats);
    }
  }
  return stats;
}

const requested=process.argv.slice(2).map(Number);
for(const e of requested.length?requested:EXCESSES)console.log(JSON.stringify(runOne(e)));
