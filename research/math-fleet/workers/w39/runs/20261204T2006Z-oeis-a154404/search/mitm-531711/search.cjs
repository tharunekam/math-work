"use strict";
// Reproducible exact finite CRT experiment for the Hou–Zeng A154404 root.
// Node.js with BigInt support. No network, file inputs or packages required.
// Search range is entirely above the previous W39 91-progression union.
// Each half branches on congruences that minimize the number of surviving
// Fibonacci–Catalan shifts. All CRT-equality arithmetic uses BigInt until an
// explicit safe-integer bound permits sorted two-list interval matching.
// A small prime that equals the residual must never count as a composite.
// The rough score ranks candidates only. The final classifier regenerates all
// eligible shifts from scratch, including any discarded by the ranking sieve.


function design(config) {
  const {lower,upper,base,residue,leftPrimes,rightPrimes,branching,keep,extraPrimes}=config;
  if (lower<=1200000000000000 || upper>=2**53) throw Error("range");
  const F=[1,2], C=[1]; while(F.at(-1)+F.at(-2)<=upper)F.push(F.at(-1)+F.at(-2));
  for(let i=1,x=1n;;i++){x=x*BigInt(4*i+2)/BigInt(i+2);if(x>BigInt(upper))break;C.push(Number(x));}
  const shifts=[...new Set(F.flatMap(f=>C.map(c=>f+c)).filter(s=>s+3<=upper))].sort((a,b)=>a-b);
  const factors=[2,3,17,19];const baseShifts=shifts.filter(s=> factors.every(p=>(residue-s)%p!==0||s+p>=lower));
  if(!baseShifts.every(s=>s<lower-1000)) { /* Any eligibility crossings stay in selection score; exact stage rebuilds. */ }
  const allPrimes=[...leftPrimes,...rightPrimes]; const modulus=allPrimes.reduce((a,p)=>a*BigInt(p),BigInt(base));
  const M=Number(modulus); if(!Number.isSafeInteger(M+upper))throw Error("modulus and interval exceed exact integer range");
  function contribution(p,r){const pp=BigInt(p),q=modulus/pp;let inv=1n;while(q*inv%pp!==1n)inv++;return BigInt(r)*q*inv%modulus;}
  const words=Math.ceil(baseShifts.length/32);
  function makeMask(p,r){const b=new Uint32Array(words);for(let j=0;j<baseShifts.length;j++){if(baseShifts[j]%p!==r||baseShifts[j]+p>=lower)b[j>>>5]|=1<<(j&31);}return b;}
  const masks=new Map([...allPrimes,...extraPrimes].map(p=>[p,Array.from({length:p},(_,r)=>makeMask(p,r))]));
  const pop=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
  function branches(primes,term){let rows=[{key:term,mask:makeMask(2,2)}];for(const p of primes){const b=[];for(const row of rows){let choices=[];for(let r=0;r<p;r++){let n=0;const m=masks.get(p)[r];for(let j=0;j<words;j++)n+=pop(m[j]&row.mask[j]);choices.push([n,r]);}
    choices.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);for(const [,r] of choices.slice(0,branching)){const m=masks.get(p)[r];b.push({key:(row.key+contribution(p,r))%modulus,mask:row.mask.map((x,j)=>x&m[j])});}
    }rows=b;}for(const row of rows)row.key=Number(row.key);return rows;}
  const left=branches(leftPrimes,contribution(base,residue));const right=branches(rightPrimes,0n).sort((a,b)=>a.key-b.key);
  function lowerBound(x){let a=0,b=right.length;while(a<b){let m=(a+b)>>>1;if(right[m].key<x)a=m+1;else b=m;}return a;}
  let eligiblePairs=0;let rows=[];let cutoff=Infinity;const freq={};const cur=new Uint32Array(words);
  function trim(){rows.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);rows=rows.slice(0,keep);cutoff=rows.at(-1)[0];}
  for(const a of left){for(const wrap of [0,1]){const off=wrap*M-a.key;const lo=lowerBound(lower+off),hi=lowerBound(upper+off+1);
   for(let i=lo;i<hi;i++){const b=right[i],n=b.key-off;if(!Number.isSafeInteger(n)||n%base!==residue||n<lower||n>upper)throw Error("CRT merge");
     for(let j=0;j<words;j++)cur[j]=a.mask[j]&b.mask[j];
     for(const p of extraPrimes){const m=masks.get(p)[n%p];for(let j=0;j<words;j++)cur[j]&=m[j];}
     let score=0;for(let j=0;j<words;j++)score+=pop(cur[j]);
     eligiblePairs++;freq[score]=(freq[score]||0)+1;if(score<=cutoff){rows.push([score,n]);if(rows.length>=2*keep)trim();}
   }
  }}trim();
  return {config,modulus:M,distinctShifts:shifts.length,afterBase:baseShifts.length,halves:[left.length,right.length],eligiblePairs,roughScoreHistogram:freq,shortlist:rows};
}

function classify(designed) {
  const {config:{upper,base,residue},shortlist}=designed;
  const F=[1,2], C=[1];
  while(F.at(-1)+F.at(-2)<=upper)F.push(F.at(-1)+F.at(-2));
  for(let t=1,x=1n;;t++){x=x*BigInt(4*t+2)/BigInt(t+2);if(x>BigInt(upper))break;C.push(Number(x));}
  const pairs=new Map();
  for(let s=0;s<F.length;s++){for(let t=0;t<C.length;t++){const shift=F[s]+C[t];if(shift+3>upper)continue;if(!pairs.has(shift))pairs.set(shift,[]);pairs.get(shift).push([s+2,t+1]);}}
  const ordered=[...pairs.keys()].sort((a,b)=>a-b);
  const small=[2];for(let i=3;i<=499;i+=2){if(small.every(p=>i%p!==0))small.push(i);}
  function pow(a,e,m){let v=1n;while(e){if(e&1n)v=v*a%m;e>>=1n;if(e)a=a*a%m;}return v;}
  function mr(p){
    for(const q of small){if(p===q)return true;if(p%q===0)return false;}
    if(p<2)return false;
    const n=BigInt(p);let e=n-1n,j=0;while(!(e&1n)){e>>=1n;j++;}
    for(const b of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
      if(b%n===0n)continue;let x=pow(b%n,e,n);if(x===1n||x===n-1n)continue;
      let good=false;for(let i=1;i<j;i++){x=x*x%n;if(x===n-1n){good=true;break;}}if(!good)return false;
    }return true;
  }
  let best=Infinity,winners=[],bins={},countsBelowOrAt12=[],seq=2166136261,firsts=[];
  for(const [rank,n] of shortlist){
    let count=0;const witnesses=[];
    for(const x of ordered){const p=n-x;if(p<3)break;if(p%2===0||!mr(p))continue;count++;witnesses.push([p,x,pairs.get(x)]);if(count>Math.max(12,best))break;}
    bins[count]=(bins[count]||0)+1;seq=Math.imul((seq^count)>>>0,16777619)>>>0;
    if(count<=12)countsBelowOrAt12.push([n,count]);if(count<best){best=count;winners=[];}if(count===best)winners.push({n,score:rank,distinctPrimeShifts:count,representationCount:witnesses.reduce((a,r)=>a+r[2].length,0),witnesses});
    if(firsts.length<4)firsts.push([n,count]);
  }
  return {tested:shortlist.length,minDistinct:best,winners,histogramClippedOnlyForCountsAbove12:bins,allAtMost12:countsBelowOrAt12,fnv1aCountSequence:seq,firsts};
}

function independentlyVerify(n) {
  const fib=[1,2],cat=[1];while(fib.at(-1)+fib.at(-2)<=n-3)fib.push(fib.at(-1)+fib.at(-2));
  let num=2n,k=2;while(num<=BigInt(n-3)){cat.push(Number(num));num=num*BigInt(4*k+2)/BigInt(k+2);k++;}
  const bound=Math.floor(Math.sqrt(n));const comp=new Uint8Array(Math.floor(bound/2)+1);
  for(let p=3;p*p<=bound;p+=2){if(!comp[p>>1])for(let x=p*p;x<=bound;x+=p+p)comp[x>>1]=1;}
  const primes=[2];for(let p=3;p<=bound;p+=2)if(!comp[p>>1])primes.push(p);
  const shiftToPairs=new Map();for(let i=0;i<fib.length;i++){for(let j=0;j<cat.length;j++){const x=fib[i]+cat[j];if(n-x<3)continue;if(!shiftToPairs.has(x))shiftToPairs.set(x,[]);shiftToPairs.get(x).push([i+2,j+1]);}}
  const primeResiduals=[],properDivisors=[];let tested=0;
  for(const [shift,ix] of [...shiftToPairs].sort((a,b)=>a[0]-b[0])){const r=n-shift;let d=0;for(const p of primes){if(p*p>r)break;tested++;if(r%p===0){d=p;break;}}if(d){properDivisors.push([shift,d]);}else primeResiduals.push({shift,p:r,indexPairs:ix});}
  return {n,shiftCount:shiftToPairs.size,exactTripleCount:primeResiduals.reduce((s,w)=>s+w.indexPairs.length,0),primeResiduals,compositeCount:properDivisors.length,sieveBound:bound,trialPrimeCount:primes.length,trialDivisions:tested,properDivisors};
}

// The seven fixed Miller–Rabin bases give deterministic primality below 2^64.
// All numbers tested in this experiment are below 1.8e15. For every final
// minimizer we separately check each residual by exhaustive trial division.


function clipSelected(designed,cap) {
  const {config:{upper,base,residue},shortlist}=designed;
  const F=[1,2], C=[1];
  while(F.at(-1)+F.at(-2)<=upper)F.push(F.at(-1)+F.at(-2));
  for(let t=1,x=1n;;t++){x=x*BigInt(4*t+2)/BigInt(t+2);if(x>BigInt(upper))break;C.push(Number(x));}
  const pairs=new Map();
  for(let s=0;s<F.length;s++){for(let t=0;t<C.length;t++){const shift=F[s]+C[t];if(shift+3>upper)continue;if(!pairs.has(shift))pairs.set(shift,[]);pairs.get(shift).push([s+2,t+1]);}}
  const ordered=[...pairs.keys()].sort((a,b)=>a-b);
  const small=[2];for(let i=3;i<=499;i+=2){if(small.every(p=>i%p!==0))small.push(i);}
  function pow(a,e,m){let v=1n;while(e){if(e&1n)v=v*a%m;e>>=1n;if(e)a=a*a%m;}return v;}
  function mr(p){
    for(const q of small){if(p===q)return true;if(p%q===0)return false;}
    if(p<2)return false;
    const n=BigInt(p);let e=n-1n,j=0;while(!(e&1n)){e>>=1n;j++;}
    for(const b of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
      if(b%n===0n)continue;let x=pow(b%n,e,n);if(x===1n||x===n-1n)continue;
      let good=false;for(let i=1;i<j;i++){x=x*x%n;if(x===n-1n){good=true;break;}}if(!good)return false;
    }return true;
  }
  let best=Infinity,winners=[],bins={},countsBelowOrAt12=[],seq=2166136261,firsts=[];
  for(const [rank,n] of shortlist){
    let count=0;const witnesses=[];
    for(const x of ordered){const p=n-x;if(p<3)break;if(p%2===0||!mr(p))continue;count++;witnesses.push([p,x,pairs.get(x)]);if(count>=cap)break;}
    bins[count]=(bins[count]||0)+1;seq=Math.imul((seq^count)>>>0,16777619)>>>0;
    if(count<cap)countsBelowOrAt12.push([n,count]);if(count<best){best=count;winners=[];}if(count===best&&count<cap)winners.push({n,score:rank,distinctPrimeShifts:count,representationCount:witnesses.reduce((a,r)=>a+r[2].length,0),witnesses});
    if(firsts.length<4)firsts.push([n,count]);
  }
  return {tested:shortlist.length,minDistinct:best,winners,histogramClippedOnlyForCountsAbove12:bins,allAtMost12:countsBelowOrAt12,fnv1aCountSequence:seq,firsts};
}

const config={
  "lower": 1200000000000001,
  "upper": 1800000000000000,
  "base": 1938,
  "residue": 1921,
  "leftPrimes": [
    29,
    37,
    43,
    53
  ],
  "rightPrimes": [
    31,
    23,
    41,
    47
  ],
  "branching": 7,
  "keep": 4096,
  "extraPrimes": [
    5,
    7,
    11,
    13,
    59,
    61,
    67,
    71,
    73,
    79,
    83,
    89,
    97,
    101,
    103,
    107,
    109,
    113,
    127,
    131,
    137,
    139,
    149,
    151,
    157,
    163,
    167,
    173,
    179,
    181,
    191,
    193,
    197,
    199
  ]
};
const dataset=design({...config,keep:1000000});
const initial=classify({...dataset,shortlist:dataset.shortlist.slice(0,4096)});
const sweep=clipSelected(dataset,4);
const deep=clipSelected({...dataset,shortlist:dataset.shortlist.slice(0,65536)},8);
const winners=deep.winners.map(w=>independentlyVerify(w.n));
console.log(JSON.stringify({config, CRTmodulus:dataset.modulus, halves:dataset.halves, eligible:dataset.eligiblePairs, scoreHistogram:dataset.roughScoreHistogram, initialMinimum:initial.minDistinct, sweepClippedAt4:sweep.histogramClippedOnlyForCountsAbove12, deepClippedAt8:deep.histogramClippedOnlyForCountsAbove12, deepBelow8:deep.allAtMost12, initialCertificate:independentlyVerify(initial.winners[0].n), winners}));
