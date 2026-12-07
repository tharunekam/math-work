// Search the no-five, ten-prime, high 3-adic valuation branch of Erdős 470.
// Every numeric rejection concerning n, sigma, or a target excess uses integer arithmetic.
const LIMIT = 10n ** 21n;
const EXCESSES = [2, 6, 14, 18, 22, 26, 34, 38, 42, 46, 54, 58, 62];
const MAX_SMALL = 62;
const bit = k => 1n << BigInt(k);
const smallMask = bit(MAX_SMALL + 1) - 1n;
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}
function primeTable(top) {
  const composite = new Uint8Array(top + 1);
  for (let p = 2; p * p <= top; ++p)
    if (!composite[p]) for (let i = p * p; i <= top; i += p) composite[i] = 1;
  return Array.from({length: top - 1}, (_, k) => k + 2).filter(p => !composite[p]);
}
function tablePrime(n, primes) {
  if (n < 2n) return false;
  for (const q of primes) {
    const p = BigInt(q);
    if (p * p > n) return true;
    if (n % p === 0n) return n === p;
  }
  throw new Error("Primality trial table exhausted");
}
// Add exactly the divisors containing the new prime factor to the subset-sum test.
// A subset of proper divisors summing to the excess has a complementary sum n.
function extendSmall(divs, sums, p, e) {
  if (p > MAX_SMALL) return [divs, sums];
  const added = [];
  for (let q = p, j = 1; j <= e && q <= MAX_SMALL; ++j, q *= p)
    for (const b of divs) if (b * q <= MAX_SMALL) added.push(b * q);
  for (const b of added) sums = (sums | (sums << BigInt(b))) & smallMask;
  return [divs.concat(added), sums];
}
function primitive(factors, n, sigma) {
  // For each prime p, n/p is a maximal proper divisor. Abundancy is monotone on divisibility.
  return factors.every(([p, e]) => {
    const power = p ** BigInt(e);
    const geo = (power * p - 1n) / (p - 1n);
    return (sigma / geo) * (geo - power) < 2n * (n / p);
  });
}
function inverse(a,m) {
  if(m===1n)return 0n;
  let aa=a%m,b=m,x=1n,y=0n;
  while(b){const q=aa/b;[aa,b]=[b,aa-q*b];[x,y]=[y,x-q*y];}
  if(aa!==1n)throw Error("Nonunit reduced multiplier");
  return (x%m+m)%m;
}
function familyTail(r,first,left,primes) {
  // After extracting every possible divisor at least first, count remaining distinct primes.
  const factors=[]; let t=r, sr=1n;
  for(let j=0;j<primes.length;++j){
    const v=BigInt(primes[j]);if(v*v>t)break;if(t%v)continue;
    if(j<first) return null;
    let e=0,g=1n;while(t%v===0n){t/=v;++e;g=g*v+1n;}
    factors.push([v,e]);sr*=g;if(factors.length>left)return null;
  }
  if(t>1n) {
    if(t<BigInt(primes[first])||!tablePrime(t,primes))return null;
    sr*=t+1n;factors.push([t,1]);
  }
  return factors.length===left?{sr,factors}:null;
}
function runSearch(options = {}) {
  const limit = options.limit ?? LIMIT;
  const exps = options.threeExponents ?? [];
  if (!options.threeExponents) for (let e=3,a=27n; a<limit; ++e,a*=3n) exps.push(e);
  const requireUncovered = options.requireUncovered !== false;
  const count = options.primeCount ?? 10;
  const maximumNodes = options.maximumNodes ?? Infinity;
  const goal = options.excesses ?? EXCESSES;
  const firstOddPrime = options.firstOddPrime ?? 7;
  const primes = primeTable(options.sieveBound ?? 450000);
  const pb = primes.map(BigInt);
  const result = {complete: true, nodes: Array(count).fill(0), endings: 0, terminalCandidates: 0,
    primitiveHits: [], witnessesDiscarded: 0, congruenceDiscarded: 0, totalNodes: 0};
  const factorStack = [];
  // Products of the smallest distinct next primes give the smallest possible tail.
  // Their p/(p-1) ratios give an upper bound for every possible tail's abundancy.
  function bounds(i, left, a, s) {
    let prod = 1n, den = 1n;
    if (i + left > primes.length) throw new Error("Tail prime table exhausted");
    for (let h = 0; h < left; h++) {
      prod *= pb[i+h];
      den *= pb[i+h] - 1n;
    }
    return a * prod < limit && s * prod > 2n * a * den;
  }
  function ending(a, s, first, divs, sums, poss) {
    result.endings++;
    const d = 2n*a-s;
    function test(p, e, pp, gs, delta) {
      if (p < pb[first] || a * pp >= limit || !tablePrime(p,primes)) return;
      result.terminalCandidates++;
      const factors = [...factorStack,[p,e]];
      if (!primitive(factors,a*pp,s*gs)) return;
      const [,coverage] = extendSmall(divs,sums,Number(p),e);
      if (requireUncovered && (coverage & bit(delta))) { result.witnessesDiscarded++; return; }
      result.primitiveHits.push({n:String(a*pp), excess:delta, factors:factors.map(([q,j])=>[String(q),j])});
    }
    for (const delta of poss) {
      const t=s-BigInt(delta);
      if (t>0n && t%d===0n) {const p=t/d; test(p,1,p,1n+p,delta);}
    }
    // If s > delta and e>=2 then s/d < p < 1+s/d. Otherwise handle the
    // small exceptional parameter explicitly to keep the self-test general.
    const last = s/d+1n;
    function powers(p) {
      if (p < pb[first] || a*p*p >= limit) return;
      for (let pp=p*p,gs=1n+p+pp,e=2; a*pp<limit; pp*=p,gs=gs*p+1n,++e) {
        const v=s*gs-2n*a*pp;
        if (v>=0n && v<=BigInt(MAX_SMALL) && poss.includes(Number(v))) test(p,e,pp,gs,Number(v));
      }
    }
    if (poss.every(delta=>s>BigInt(delta))) {powers(last);return;}
    for (let j=first; j<primes.length && pb[j]<=last; ++j) powers(pb[j]);
    if (last>pb.at(-1)) throw new Error("Exceptional tail interval exceeds table");
  }
  function visit(a,s,first,left,divs,sums,poss) {
    if (!result.complete) return;
    if (++result.totalNodes > maximumNodes) {result.complete=false;return;}
    result.nodes[count-left]++;
    if (a>=limit || s>=2n*a) return;
    const g=gcd(s,2n*a);
    const allowed=poss.filter(delta=>BigInt(delta)%g===0n);
    if (!allowed.length) {result.congruenceDiscarded++;return;}
    const open=requireUncovered ? allowed.filter(delta=>(sums & bit(delta))===0n) : allowed;
    if (!open.length) {result.witnessesDiscarded++;return;}
    if(left>1){
      const mod=s/g, top=(limit-1n)/a, small=BigInt(options.crtMax??4);
      if(top/mod <= small){
        result.crtNodes=(result.crtNodes||0)+1;
        const iv=inverse(2n*a/g,mod);
        for(const delta of open) {
          let r=(mod-((BigInt(delta)/g)*iv)%mod)%mod;
          if(r===0n)r+=mod;
          for(;r<=top;r+=mod) {
            const rs=familyTail(r,first,left,primes);
            result.crtCandidates=(result.crtCandidates||0)+1;
            if(rs && s*rs.sr-2n*a*r===BigInt(delta)) {
              const fs=[...factorStack,...rs.factors];
              if(!primitive(fs,a*r,s*rs.sr))continue;
              let dv=divs,ss=sums;for(const [q,j] of rs.factors)[dv,ss]=extendSmall(dv,ss,Number(q),j);
              if(!requireUncovered || !(ss&bit(delta)))result.primitiveHits.push({n:String(a*r),excess:delta,factors:fs.map(([p,j])=>[String(p),j])});
            }
          }
        }
        return;
      }
    }
    if (left===1) {ending(a,s,first,divs,sums,open);return;}
    for (let i=first; ; ++i) {
      if (!bounds(i,left,a,s)) break; // both bounds worsen with i
      const p=pb[i];
      for (let pp=p,gs=p+1n,e=1; a*pp<limit; pp*=p,gs=gs*p+1n,++e) {
        const aa=a*pp,ss=s*gs;
        if (ss>=2n*aa) break; // all higher powers only increase abundancy
        if ((aa * pb[i+1] ** BigInt(left-1))>=limit) break;
        if (!bounds(i+1,left-1,aa,ss)) continue; // extra p powers can improve abundancy
        const [dv,cv]=extendSmall(divs,sums,primes[i],e);
        factorStack.push([p,e]);
        visit(aa,ss,i+1,left-1,dv,cv,open);
        factorStack.pop();
        if (!result.complete) return;
      }
    }
  }
  const first=primes.findIndex(p=>p>=firstOddPrime);
  for(const e of exps) {
    const a=3n**BigInt(e);
    if(a>=limit) continue;
    const [dv,cv]=extendSmall([1],3n,3,e);
    factorStack.push([3n,e]);
    visit(a,(3n*a-1n)/2n,first,count-1,dv,cv,goal);
    factorStack.pop();
    if(!result.complete)break;
  }
  return result;
}
function selfTest() {
  const primes = primeTable(1000);
  if (!tablePrime(997n,primes) || tablePrime(899n,primes)) throw Error("primality self-test");
  // Direct trial factorization provides a separately computed reference, including 945.
  const cutoff=100000, expected=[];
  for(let n=3;n<cutoff;n+=6) {
    let r=n, f=[],sigma=1;
    for(let p=3; p<=r; p+=2) {
      if(r%p)continue;
      let e=0,power=1,gs=1;
      while(r%p===0){r/=p;++e;power*=p;gs+=power;}
      f.push([p,e,power,gs]);sigma*=gs;
    }
    const d=sigma-2*n;
    if(f.length===3 && d>=1 && d<=62 &&
      f.every(([p,e,power,gs])=>(sigma/gs)*(gs-power)<2*n/p))expected.push(n);
  }
  const result=runSearch({limit:BigInt(cutoff),primeCount:3,threeExponents:[1,2,3,4,5,6,7,8,9,10],
    firstOddPrime:5,excesses:Array.from({length:62},(_,i)=>i+1),sieveBound:1000,requireUncovered:false});
  const actual=result.primitiveHits.map(x=>Number(x.n)).sort((a,b)=>a-b);
  if(!expected.includes(945)||String(actual)!==String(expected)) {
    throw Error("Primitive-abundance positive control: expected "+expected+", got "+actual);
  }
  return {cutoff,expected,actual};
}
const [arg] = process.argv.slice(2);
if (arg === "--self-test") {
  console.log(JSON.stringify(selfTest()));
} else {
  const opts={};
  if (arg !== undefined) {
    if(!/^\d+$/.test(arg)||Number(arg)<3) throw Error("Expected a 3-adic exponent >=3");
    opts.threeExponents=[Number(arg)];
  }
  const t=Date.now();
  const result=runSearch(opts);
  console.log(JSON.stringify({...result,elapsedSeconds:(Date.now()-t)/1000}));
  if(!result.complete || result.primitiveHits.length) process.exitCode=1;
}
