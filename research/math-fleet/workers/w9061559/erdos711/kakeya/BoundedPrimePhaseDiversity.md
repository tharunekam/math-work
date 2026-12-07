# Endpoint expansion with bounded diversity of prime phases

This is a structured extension of EndpointLogarithmicSaving.md to independently placed integer progressions, including starts of unbounded height. It addresses the modular child at its exact j=3 budget for a broad but restricted class of phase assignments. The unrestricted modular child is still open.

## Statement

Fix a>=0 and C0>=1. For each prime p<=n choose any subset R_p of residues modulo p with |R_p|<=C0(log(2p))^a. Let A be a finite set of integers, and suppose for each distinct positive step d in D subset [1,n], A contains k successive terms of a progression with first term s_d such that s_d mod p belongs to R_p for every prime p dividing d. The sets R_p may vary arbitrarily with p and n; no common small integer labels or consistency across prime powers is assumed.

There is C depending only on a,C0 such that if k>=C(n/log(2n))^(1/3), the chosen progressions admit distinct representatives. The same holds for all sufficiently large cyclic moduli P divisible by every prime <=n, provided the chosen cyclic progression starts obey these same local conditions. Thus the restricted modular expansion predicate holds with b=1, k=ceil(C(n/log(2n))^(1/3)), and (n k+1)^3<=n^4 for all sufficiently large n. The phase hypothesis is not a property of general arbitrary cyclic starts.

A second variant permits |R_p|<=C0(log(2n))^a for every p instead (rather than log(2p)). Then the same conclusion holds with k>=C(n log log(3n)/log(2n))^(1/3), still inside the exact j=3 budget.

## 1. Local prime-window bound

Use the notations X,Y,z,R(z),v(z),M,w of EndpointLogarithmicSaving.md. Its uniform relative sieve (S), moments (M1) and sparse estimate (M2) depend only on the period set and apply to arbitrary independent phases. We may use them for rows in a block of 2XL slots with union at most 2m instead of XL and m: the true-fibre second moment changes only by the square of the span constant; the high-degree cutoff can remain L/K by increasing the absolute K, so low-site incidences account for at most 2mL/K. The complementary quotient cutoff becomes 4L; the diagonal is at most 2m^2. The same calculations prove L^3<<sqrt(Mm) and the unrestricted L^3<<X with absolute modified constants. We need this constant-factor flexibility for localization below.

Set z'=w^B, where B is a fixed integer >=2a+14, and choose W sufficiently large depending on B so that log z'<=w/2 for w>=W. For a subfamily in R(z) with each period having a prime divisor in (z',z], assign one such label p(e) to its row. Let B_z=max(1,max_{p<=z}|R_p|), so B_z<<_{a,C0} w^a for w>=W. For a site u define omega_R(u) to count primes p in (z',z] for which u mod p is in R_p. On the e row, primes p dividing e contribute at most omega(e), the number of prime factors of e in that window. For primes not dividing e, the index is restricted to at most |R_p| residue classes mod p. Uniformly in every start, the average of omega_R along that row is at most
    omega(e)+B_z(sum_{p<=z}1/p+Y/L).
If m<=M/w^4, (M2) gives L^3<<M/w^2 already. Otherwise the relative sieve bound sum_{e in D}omega(e)<<M(1+log w) gives mean omega_R over all incidences O_{a,C0}(w^(a+5)). This uses L>=X^(3/10), with smaller L immediate as before. Taking T=ceil(C1 w^(a+5)) and discarding sites with omega_R>T loses at most mL/100 incidences. At a retained high-degree site, the rows can be bucketed by their assigned p(e), with at most T nonempty buckets: p(e) divides e and u mod p(e) is necessarily allowed. The large-bucket argument and true-fibre pruning in the endpoint note apply without any further phase assumption, giving >>m L^3/T marked paths.

For a label q=p(e)=p(d) shared by two rows at u, let r=u mod q. The two endpoints x,w0 of a marked path belong to the same residue class r modulo q (the midpoint is taken at an integer row index). If the d row has first term s_d, then w0=2x-s_d mod d. For fixed q,r define
    E_{q,r}=sum_{d in D:q|d} sum_{b mod d:b=r mod q} M_d(b)^2,
where M_d(b) counts the high-degree sites in residue b. The map b -> 2b-s_d mod d preserves residue r for relevant rows (s_d=r mod q) and is at most two-to-one. Thus Cauchy–Schwarz bounds their possible endpoint pairs by sqrt(2) E_{q,r}. The exact recovered pair determines u and the preimage multiplicity is O(A0), as in the endpoint proof.

The proof of (E) in EndpointLogarithmicSaving.md applies unchanged to E_{q,r}, uniformly in r. On a row, the count of sites congruent to r mod q is <=1+L gcd(e,q)/q, or zero. In the off-diagonal count the compressed index classes are selected by v=u=r mod q rather than zero; after dividing their difference by q, the same arbitrary translated congruence arises. The uniform relative sieve in slope residue classes and all Fourier bounds are unchanged. The span 2XL only changes the constant and complementary quotient range to 4L. Consequently E_{q,r}<<M^2[q^(-2)+log(2L)^9/L]. Summing over allowed r for each q costs at most B_z:
    m L^3/T << A0 B_z M^2 [1/z' + Y log(2L)^9/L].
Using A0<<w, M/m<=w^4 and the choice of B gives L^3<<_{a,C0} M/w^2<<X/(w log X), since w<=log X and Y=X^delta. This proves the same local prime-window estimate, now for arbitrary independent starts satisfying the phase diversity condition, even when the union has at most 2m sites.

For a fixed X, partition the periods into the decreasing windows using z_{i+1}=(log z_i)^B, starting from Y and stopping at log z_t<W. For each group choose an even length L_i with cube strictly exceeding its local bound C X/(log X log z_i), or C' X/log X for the final group. Then any family of r distinct steps in that group and with length L_i contained in 2XL_i slots has union >2r. The final group follows from (M2). The same geometric sum of window costs gives sum_i L_i<<_{a,C0} (X/log(2X))^(1/3) for every dyadic X, with bounded X treated by enlarging the constant.

## 2. From local blocks to arbitrary separation and one common length

For a group in (X/2,X], write L=L_i and M0=XL. Given a family of m_i progressions of length k>=2L (with any starts), split each into t=floor(k/L) consecutive disjoint chunks of length L, discarding the final remainder. Assign each chunk to the block index b=floor(first/M0). Its points lie in [bM0,(b+2)M0) because its span is (L-1)d<M0. The starts of chunks from the same row are separated by Ld>M0/2, hence at most two chunks from one row have the same block index. Within each block retain one chunk per distinct row. Their union has more than twice their number of rows by the preceding local bound, hence at least the number of all chunks assigned there. Every point of A is in at most two of the enlarged spatial blocks. Summing gives t m_i<=2|A|, so m_i<=4 |A| L_i/k.

This bound applies separately to each group and dyadic band, using the same A. The sum of all L_i over the bands is O_{a,C0}((n/log(2n))^(1/3)): as in the endpoint note the large bands sum geometrically and the small bands are negligible. Take k>=4 sum L_i (and increase the constant so k>=2L_i for all groups). Then |D|<=|A| for every family, and the same estimate applies to every subfamily using just its union. Hall gives distinct representatives for the actual chosen progressions. No folding by a modulus that changes the phases is used.

For a cyclic modulus P divisible by all primes <=n and P>n(n-1), if a family violates Hall then its union has s<|D|<=n. The circle gap argument in FiniteModulus.md provides a simultaneous integer lift preserving every step, since P>ns. Lifting changes a residue representative only by multiples of P, preserving all allowed prime phases. It contradicts the preceding integer result. One can take P a sufficiently large multiple of the product of the primes <=n; the registered child does not require P prime. Since k=O((n/log n)^(1/3)), the +1 endpoint budget is satisfied for j=3 eventually. This remains a restricted theorem, not a universal choice of P solving the child.

## 3. A cutoff-dependent polylogarithmic diversity bound

Suppose instead |R_p|<=C0(log(2n))^a for all p. In dyadic bands X>=sqrt n use just one prime window: z=Y=X^delta and z'=(log X)^B, with B>=2a+16. Here M=X. In the sparse case m<=X/(log X)^4, (M2) gives L^3<<X/(log X)^2. In the dense case use the same phase-marking argument with T=O((log X)^(a+5)), A0=O(log X), M/m<=(log X)^4, and B_z=O_{a,C0}((log X)^a), since log n and log X are comparable. It gives L^3<<X/(log X)^2 for this active window, by the choice of B. For its complement R(z') the relative sparse bound gives L^3<<M(z')<<X log log X/log X. These two groups therefore have length sum O((X log log X/log X)^(1/3)). For X<sqrt n ignore all phase restrictions and use the earlier absolute local bound L^3<<X, giving negligible total O(n^(1/6)) in the sum of lengths. The same chunk localization proves the second stated threshold and restricted cyclic result. For clarity the first, prime-dependent diversity bound is stronger and preserves the full endpoint log exponent.

The finite executable audit below exercises the shifted congruence, phase-support count, residue-energy inequality, and spatial block multiplicities including signed and very large starts. These are written deductions using the previous branch's analytic bounds, not Lean or registry verdicts. The near-linear prize and unrestricted modular j>=3 remain open.

## Exact finite audit source

```js
"use strict";
function auditPhaseWindows(){
  "use strict";
  const mod=(a,b)=>((a%b)+b)%b, floor=(a,b)=>(a-mod(a,b))/b;
  const check=(t,s)=>{if(!t)throw Error(s)};
  let configurations=0,phaseChecks=0,paths=0,energyChecks=0,supportChecks=0,chunks=0,blockRowChecks=0,siteBlockChecks=0,negativeControls=0;
  const primes=[3n,5n,7n,11n,13n];
  const allowed=p=>new Set([0n,mod(p-1n,p)]);
  for(const X of [40,70,110])for(const L of [4,6,8])for(const start of [-1000n,0n,10n**34n+11n]){
    const D=[];
    for(let e=BigInt(Math.floor(X/2)+1);e<=BigInt(X);e++){
      const factors=primes.filter(p=>e%p===0n);if(!factors.length)continue;
      const residues=Array.from({length:Number(e)},(_,i)=>BigInt(i)).filter(a=>factors.every(p=>allowed(p).has(a%p)));
      const a=residues[Number(e%BigInt(residues.length))], b=start+mod(a-start,e);
      const row=Array.from({length:L},(_,j)=>b+BigInt(j)*e);
      D.push({e,p:factors[0],a,b,row});
      for(const u of row)for(const p of factors){check(allowed(p).has(mod(u,p)),"phase membership");phaseChecks++}
    }
    const site=new Map();
    for(const d of D)for(const u of d.row){if(!site.has(u))site.set(u,[]);site.get(u).push(d)}
    const V=new Set([...site].filter(([,g])=>g.length>=2).map(([u])=>u));
    for(const u of V){
      const g=site.get(u),support=primes.filter(p=>allowed(p).has(mod(u,p))).length;
      check(new Set(g.map(d=>d.p)).size<=support,"phase support");supportChecks++;
      for(const e of g)for(const d of g)if(d.e!==e.e&&d.p===e.p){
        const i=e.row.indexOf(u);
        for(let j=i%2;j<L;j+=2)if(j!==i){
          const w=e.row[j],x=(u+w)/2n;if(!V.has(x)||!V.has(w))continue;
          check(mod(x,e.p)===mod(u,e.p)&&mod(w,e.p)===mod(u,e.p)&&mod(w-2n*x+d.a,d.e)===0n,"shifted marked identity");paths++;
        }
      }
    }
    for(const d of D){
      const q=d.p,r=mod(d.a,q),C=new Map();
      for(const u of V)if(mod(u,q)===r){const b=mod(u,d.e);C.set(b,(C.get(b)||0n)+1n)}
      let E=0n,J=0n;for(const [b,c] of C){E+=c*c;J+=c*(C.get(mod(2n*b-d.a,d.e))||0n)}
      check(J*J<=2n*E*E,"shifted doubling bound");energyChecks++;
    }
    const M=BigInt(X*L),blocks=new Map(),pointBlocks=new Map();
    for(const d of D){
      const begin=d.b+BigInt(Number(d.e%5n)-2)*M*d.e;
      for(let t=0;t<7;t++){
        const first=begin+BigInt(t*L)*d.e,B=floor(first,M);
        if(!blocks.has(B))blocks.set(B,new Map());
        const R=blocks.get(B);R.set(d.e,(R.get(d.e)||0)+1);chunks++;
        for(let j=0;j<L;j++){
          const x=first+BigInt(j)*d.e;check(B*M<=x&&x<(B+2n)*M,"chunk localization");
          if(!pointBlocks.has(x))pointBlocks.set(x,new Set());pointBlocks.get(x).add(B);
        }
      }
    }
    for(const R of blocks.values())for(const v of R.values()){check(v<=2,"chunk repeat");blockRowChecks++}
    for(const B of pointBlocks.values()){check(B.size<=2,"site count");siteBlockChecks++}
    configurations++;
  }
  try{check(allowed(5n).has(2n),"invalid residue control")}catch(e){negativeControls++}
  check(paths>0&&negativeControls===1,"nonvacuous audit");
  return {configurations,phaseChecks,paths,energyChecks,supportChecks,chunks,blockRowChecks,siteBlockChecks,negativeControls};
}
console.log(JSON.stringify(auditPhaseWindows(),null,2));
```

## Output

```json
{
  "configurations": 27,
  "phaseChecks": 5076,
  "paths": 197,
  "energyChecks": 585,
  "supportChecks": 564,
  "chunks": 4095,
  "blockRowChecks": 3217,
  "siteBlockChecks": 24489,
  "negativeControls": 1
}
```
