import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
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


// Positive Type-I witness search for 5/p. All returned tuples are validated
// against the original three-denominator identity using BigInt arithmetic.
const SEEDS = [[5,1,14,9],[5,1,9,14],[1,25,14,9],[1,25,9,14],[15,5,29,194],[15,5,194,29],[49,1,174,69],[8,73,39,599],[8,32,539,19],[25,2,19,329],[31,15,974,74],[7,49,69,174],[35,19,104,1119],[49,1,69,174],[5,50,329,19],[5,74,29,319],[5,97,129,94],[7,49,174,69],[8,73,599,39],[8,32,19,539],[11,32,1019,19],[16,8,19,539],[22,25,469,129],[22,32,259,299],[25,2,329,19],[10,82,79,519],[11,33,149,134],[11,33,134,149],[11,94,639,89],[19,94,2459,69],[22,8,1019,19],[25,24,179,419],[25,24,419,179],[27,67,89,2744],[31,15,74,974],[1,191,239,4],[1,139,29,24],[1,262,69,19],[1,661,174,19],[1,683,244,14],[1,239,299,4],[1,359,449,4],[1,379,4,474],[1,211,24,44],[5,97,94,129],[5,74,319,29],[8,541,4439,39],[10,73,529,69],[10,82,519,79],[11,55,354,94],[16,46,19,3099],[19,71,199,644],[25,25,174,449],[31,32,859,179],[31,32,179,859],[31,67,114,2824],[32,58,79,3759],[32,2,19,539],[32,2,539,19],[35,43,944,279],[37,37,7449,34],[37,94,4629,139],[40,67,479,1119],[44,59,30059,19],[44,47,5759,79],[49,11,34,3884],[50,355,199,22299],[55,41,2074,299],[55,67,624,1624],[59,10,699,249],[61,19,1339,264],[67,90,4499,449],[67,30,749,899],[73,5,4594,29],[81,59,314,6164],[83,58,549,3639]];
const SPLIT = 1000000;
const UPPER = 10000000000000000000n;

function parseP(value) {
  if (typeof value === "number" && !Number.isSafeInteger(value))
    throw RangeError("Pass large denominators as decimal strings or BigInts");
  const p = BigInt(value);
  if (p < 2n || p > UPPER) throw RangeError("Expected an integer between 2 and 10^19");
  return p;
}

// Return the canonical Type-I triple when all integer equalities hold.
function verifyTypeI(value, tuple) {
  const p = parseP(value);
  if (!Array.isArray(tuple) || tuple.length !== 5) return null;
  const [tag,a,d,f,e] = tuple.map(BigInt);
  if (tag !== 1n || a <= 0n || d <= 0n || f <= 0n || e <= 0n) return null;
  const modulus = 5n*a*d;
  if (f*e !== a*modulus+1n || (p+f)%modulus !== 0n) return null;
  const c = (p+f)/modulus, h = c*e-a;
  const x = a*h*d*p, y = a*c*d, z = h*c*d;
  if (x <= 0n || y <= 0n || z <= 0n || 5n*x*y*z !== p*(x*y+x*z+y*z)) return null;
  return [x,y,z];
}

function inverse(x,m) {
  let oldR=x, r=m, oldS=1, s=0;
  while (r!==0) {
    const q=Math.floor(oldR/r);
    [oldR,r]=[r,oldR-q*r];
    [oldS,s]=[s,oldS-q*s];
  }
  return oldR===1 ? (oldS<0?oldS+m:oldS) : 0;
}

function makeSieve(limit) {
  const spf = new Uint32Array(limit+1);
  for (let p=2;p*p<=limit;++p) {
    if (spf[p]) continue;
    for (let n=p*p;n<=limit;n+=p) if(!spf[n]) spf[n]=p;
  }
  return spf;
}

function divisors(k,spf) {
  const all=[1];
  while (k>1) {
    const p=spf[k] || k, size=all.length;
    let power=1;
    do {
      k/=p; power*=p;
      for (let i=0;i<size;++i) all.push(all[i]*power);
    } while (k%p===0);
  }
  return all;
}

/** Search a list in a single product-ordered pass. Results preserve input order.
 * A null entry means no positive witness was found up to maxProduct=a*d
 * and among the optional historical seeds. No primality test is required.
 */
function solveTypeIBatch(values, {maxProduct=50000,minProduct=1,useSeeds=true}={}) {
  if(!Number.isSafeInteger(maxProduct) || maxProduct<1 || 5*maxProduct*maxProduct+1>Number.MAX_SAFE_INTEGER)
    throw RangeError("Product bound exceeds the exact Number arithmetic range");
  if(!Number.isSafeInteger(minProduct) || minProduct<1 || minProduct>maxProduct)
    throw RangeError("Invalid lower product bound");
  const states=Array.from(values,(v,i)=>{
    const p=parseP(v);
    return {p,i,hi:Number(p/BigInt(SPLIT)),lo:Number(p%BigInt(SPLIT))};
  });
  const mod=(o,m)=>((o.hi%m)*SPLIT+o.lo)%m;
  const result=Array(states.length).fill(null);
  let remaining=[];
  for(const o of states) {
    if(useSeeds) for(const [a,d,f,e] of SEEDS) {
      const m=5*a*d;
      if((mod(o,m)+f)%m===0) {
        const candidate=[1,a,d,f,e];
        if(verifyTypeI(o.p,candidate)) {result[o.i]=candidate;break}
      }
    }
    if(!result[o.i]) remaining.push(o);
  }
  if(!remaining.length) return result;
  const spf=makeSieve(maxProduct);
  for(let k=minProduct;k<=maxProduct && remaining.length;++k) {
    const m=5*k, choices=divisors(k,spf), next=[];
    for(const o of remaining) {
      const r=m-mod(o,m);
      if(r===m){next.push(o);continue}
      const rr=inverse(r,m);
      if(!rr){next.push(o);continue}
      for(const a of choices) {
        const N=a*m+1, d=k/a;
        // N<m², so the smaller of f,e is <m. Its residue is uniquely r
        // for f, or inverse(r) for e. These two tests exhaust this (a,d).
        let f,e;
        if(N%r===0){f=r;e=N/r}
        else if(N%rr===0){e=rr;f=N/rr}
        else continue;
        const candidate=[1,a,d,f,e];
        if(verifyTypeI(o.p,candidate)){result[o.i]=candidate;break}
      }
      if(!result[o.i]) next.push(o);
    }
    remaining=next;
  }
  return result;
}

function solveTypeI(p, options) { return solveTypeIBatch([p],options)[0]; }

function checkWeightedOrdered(p, row) {
  const [a,d,f]=row.map(BigInt), m=5n*a*d, t=5n*a*a*d+1n;
  if (!(a>0n && d>0n && f>0n && t%f===0n && (p+f)%m===0n)) throw Error('Bad Type-I factorization for '+p);
  const e=t/f,v=(p+f)/m,h=v*e-a,x=a*v*d,y=h*v*d,z=a*h*d*p;
  if (!(0n<x && x<y && y<z && 5n*x*y*z===p*(x*y+x*z+y*z) &&
      p<5n*x && 5n*x<=3n*p && x%a===0n && x%v===0n && 5n*x-p===f && v+p*a===f*h))
    throw Error('Ordered Egyptian or weighted-divisor identity failed for '+p);
}
function replay19(parent,oldBank,i,hash) {
  if (!Number.isSafeInteger(i) || i<0 || i>=90) throw Error('Expected a shard index from 0 through 89');
  const low=10n**18n+BigInt(i)*10n**17n, high=low+10n**17n;
  const {indices,metadata}=canonicalSurvivors(parent,high,low);
  const other=canonicalSurvivors(parent,high,low,[23,43,29,19,59]);
  if(indices.length!==other.indices.length || indices.some((k,j)=>k!==other.indices[j])) throw Error('Independent wheels disagree');
  const rules=oldBank.map(row=>{
    const [a,d,f]=row,m=5*a*d; if(!Number.isSafeInteger((m-1)*(278460%m)+1+f))throw Error('Unrepresentable modular comparison');
    return [m,278460%m,f,row];
  });
  if(rules.length!==1684)throw Error('Unexpected base bank');
  const misses=[],familiesHit=new Map(); let bankHits=0;
  for(const k of indices) {
    const p=278460n*BigInt(k)+1n;
    let hit=null;
    for(const [m,w,f,row] of rules) if(((k%m)*w+1+f)%m===0){hit=row;break}
    if(hit) {checkWeightedOrdered(p,hit);bankHits++} else misses.push([k,p.toString()]);
  }
  let todo=misses.map((row,j)=>j); const out=Array(misses.length);
  for(const [minProduct,maxProduct] of [[1,1000],[1001,10000],[10001,100000],[100001,500000]]) {
    if(!todo.length)break;
    const found=solveTypeIBatch(todo.map(j=>misses[j][1]),{minProduct,maxProduct,useSeeds:false}),remaining=[];
    found.forEach((w,pos)=>{
      const j=todo[pos]; if(!w){remaining.push(j);return}
      const [tag,a,d,f,e]=w; if(tag!==1)throw Error('Bad witness kind');
      checkWeightedOrdered(BigInt(misses[j][1]),[a,d,f]);
      out[j]=[...misses[j],a,d,f,e]; const key=[a,d,f].join(',');familiesHit.set(key,(familiesHit.get(key)||0)+1);
    });
    todo=remaining;
  }
  if(bankHits+misses.length!==indices.length)throw Error('Accounting failure');
  return {shard:i,exclusiveLower:String(low),inclusiveUpper:String(high),survivors:indices.length,firstK:indices[0],lastK:indices[indices.length-1],
    orderedIndexLinesSHA256:hash(indices.join('\n')+'\n'),baseWitnesses:bankHits,additionalWitnesses:misses.length-todo.length,
    unresolved:todo.map(j=>misses[j]),independentWheelPeriods:[metadata.period,other.metadata.period],supplement:out.filter(Boolean)};
}
const [parentPath,bankPath,shard,out]=process.argv.slice(2);
if(!out)throw Error('node certify-shard.mjs registered-R2.lean families-1e18.json 0..89 output.json');
const hash=s=>createHash('sha256').update(s).digest('hex');
const parent=readFileSync(parentPath,'utf8'), bankText=readFileSync(bankPath,'utf8');
if(hash(parent)!=='fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544')throw Error('Registered R2 changed');
const bank=JSON.parse(bankText);
if(hash(JSON.stringify(bank))!=='d57f8f70013eb90b962b8acdf02a795c0b39b7a3fecbbfd7bbf3803828b60769')throw Error('Baseline bank changed');
const receipt=replay19(parent,bank,Number(shard),hash);
writeFileSync(out,JSON.stringify(receipt)+'\n');
console.log(receipt.shard,receipt.survivors,receipt.additionalWitnesses,receipt.unresolved.length);
if(receipt.unresolved.length)process.exitCode=1;
