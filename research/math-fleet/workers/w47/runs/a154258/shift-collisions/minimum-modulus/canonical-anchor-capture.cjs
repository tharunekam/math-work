"use strict";
/*
Canonical-anchor capture of large-prime profiles, independent exact replay.
Input: 4a7fdf5a24f5eb17a12b138ce61b3e8c430141e0:research/math-fleet/workers/w47/runs/a154258/shift-collisions/minimum-modulus/ten-factor-profiles.json
Git blob 4ede81868af0846e0b58479aa10a51c595882a70
This file concerns the finite mixed-parity obstruction, not the Sun root.

For each prime p >= cutoff and each residue class C of at least three sample
indices, let a be its least INDEX (not its least Fibonacci shift). For j != a,
write |v[j]-v[a]| = smallProduct * d[a][j] by removing only primes < cutoff.
Since p does not divide smallProduct, membership in C is equivalent to
p | d[a][j]. Set d[a][a] = 0. Let g be the gcd of d[a][j] for j in C with
j > a. The set is nonempty and its entries are positive, so g > 0; p | g,
hence g > 1. Every index of C has g | d[a][j] (including a). Conversely,
g | d[a][j] implies p | d[a][j] and j is in C. Thus the full mask equals C.

It suffices to close {0} under gcd with the DISTINCT suffix residuals j > a,
omitting 1: by induction on the selected subset, any subset gcd other than
1 belongs to the final set. In the induction, if a predecessor gcd is 1
then the next gcd is 1 as well, so pruning it is safe. The independent
closure replay checks every retained gcd against each distinct suffix value.
The target g is in that set. Its mask has no index smaller than a and
contains at least three points, so the early rejection in this program
cannot discard it. The exact full mask is looked up among the archived
negative-labelled options. A class of size at most two needs only the
existing arbitrary-pair fallback. The algorithm makes no primality
assumption on a retained gcd and does not factor any large residual.

Result: 1,406 distinct canonical large-class masks, exactly the entire
archived negative-label set, each once. This reduces the previous 69,470
closure values and 17,599,374 closure pairs to 34,434 values and 5,803,851
pairs. The source is an exact BigInt computation and a written proof of
the certificate compression, not a Lean kernel receipt. To formalize,
instantiate the existing FiniteGcdCapture bridge with a suffix finset,
adjoin 1 if using the unpruned generic closure theorem, and prove that
a minimal anchor has no earlier residue member; then lift the filtered
suffix mask to the full sample with the anchor. No change to the
existing finite-cover kernel job is required.
*/

function suffixCapture(profiles){
  const gcd=(a,b)=>{while(b!==0n){[a,b]=[b,a%b]}return a};
  const fib=[0n,1n];for(let i=2;i<=2*profiles.endpoint;i++)fib.push(fib[i-1]+fib[i-2]);
  const v=[9n,14n,17n,22n,30n,59n];for(let i=6;i<=profiles.endpoint;i++){v.push(fib[i]**2n+fib[2*i-1]);if(i%3===1)v.push(fib[i]**2n+fib[2*i-3]);}
  if(v.length!==profiles.N||new Set(v).size!==v.length)throw Error("sample");
  const primes=[];for(let n=2;n<profiles.cutoff;n++)if(primes.every(p=>n%p!==0))primes.push(n);
  const N=v.length, d=Array.from({length:N},()=>Array(N).fill(0n));
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){let x=v[i]-v[j];if(x<0n)x=-x;const original=x;let removed=1n;for(const p of primes){const q=BigInt(p);while(x%q===0n){x/=q;removed*=q;}}if(x<=0n||x*removed!==original)throw Error("factor witness");d[i][j]=d[j][i]=x;}
  const options=new Map();profiles.options.forEach((o,k)=>{if(o.label<0)options.set(o.m,k)});
  let constructionGcds=0,retainedDivisors=0,suffixClosedPairs=0,maskChecks=0,canonicalClasses=0,earlyRejected=0,maxRetained=0;const captured=new Set(),rows=[];
  for(let a=0;a<N;a++){
    const suffix=d[a].slice(a+1), distinct=[...new Set(suffix)];
    const S=new Set([0n]);
    for(const x of distinct){for(const y of [...S]){const g=gcd(x,y);constructionGcds++;if(g!==1n)S.add(g);}}
    retainedDivisors+=S.size;maxRetained=Math.max(maxRetained,S.size);
    for(const x of distinct)for(const y of S){const g=gcd(x,y);if(g!==1n&&!S.has(g))throw Error("not closed");suffixClosedPairs++;}
    let local=0;
    for(const g of S){
      if(g<=1n)continue;
      let early=false;
      for(let j=0;j<a;j++){maskChecks++;if(d[a][j]%g===0n){early=true;break}}
      if(early){earlyRejected++;continue}
      let card=1,mask=1n<<BigInt(a);
      for(let j=a+1;j<N;j++){maskChecks++;if(d[a][j]%g===0n){mask|=1n<<BigInt(j);card++}}
      if(card<3)continue;
      const key=mask.toString(16),k=options.get(key);
      if(k===undefined||profiles.options[k].n!==card)throw Error("missing class "+a+" "+key);
      if(captured.has(k))throw Error("duplicate canonical profile");
      captured.add(k);canonicalClasses++;local++;
    }
    rows.push({anchor:a,suffixDistinct:distinct.length,retained:S.size,canonicalClasses:local});
  }
  if(captured.size!==options.size)throw Error("not all negative profiles reconstructed");
  return {sample:N,cutoff:profiles.cutoff,constructionGcds,retainedDivisors,suffixClosedPairs,maskChecks,canonicalClasses,earlyRejected,maxRetained,negativeProfiles:options.size,distinctCaptured:captured.size,rows};
}

module.exports = { suffixCapture };
if (typeof require !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const p = JSON.parse(fs.readFileSync(process.argv[2] || path.join(__dirname, "ten-factor-profiles.json"), "utf8"));
  console.log(JSON.stringify(suffixCapture(p), null, 2));
}
