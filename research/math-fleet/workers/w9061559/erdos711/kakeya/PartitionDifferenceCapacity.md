# Partitioned difference capacity of a progression union

Written proof and finite replay, not a Lean or official verdict. This is a necessary structural condition for unrestricted deficient shifts, not a proof of the prize root or the universal modular expansion child. It is independent of the degree condition in TwoPositionGrid.md.

## 1. Exact capacity inequality

Let D be a nonempty subset of [1,n], with m=|D|. For each d choose an integer progression R_d of L_d>=1 terms and step d. Let A contain their union, and partition A into t>=1 disjoint sets A_i (empty parts are allowed). Define

    Delta_i = {v-u : u,v in A_i, u<v},
    c_D(h) = #{d in D : d divides h},
    ell_di = |R_d intersect A_i|,
    C = sum_i sum_{h in Delta_i} c_D(h).

Then

    C >= sum_{d,i} max(ell_di-1,0)
      >= sum_d max(L_d-t,0).                                  (1)

For every nonempty intersection R_d intersect A_i, subtract its smallest point from all the other points. The resulting ell_di-1 strictly positive distinct integers all belong to Delta_i and are divisible by d. The triple (i,h,d) identifies each such gap within that row and color uniquely. Summing over triples proves the first inequality. For each row the sum of the ell_di is L_d, and at most min(t,L_d) colors are nonempty. This proves the second inequality. In particular the weighted capacity is valid even when the coloring was chosen adaptively after seeing the entire configuration.

A separate pair inequality records repetitions:

    sum_i sum_{u<v in A_i} c_D(v-u)
        >= sum_{d,i} binom(ell_di,2).                         (2)

Each pair in a row contributes a triple (i,u,v,d) to the left. If all L_d>=k, Cauchy-Schwarz gives, row by row, sum_i binom(ell_di,2) >= (L_d^2/t-L_d)/2. For k>=t this is at least (k^2/t-k)/2.

Both inequalities hold for an arbitrary covering by sets instead of a partition if each point is assigned to one containing set first. The capacities computed on the original covering sets can only be larger.

## 2. Necessary additive disorder at an actual exceptional shift

Consider H consecutive integer slots with all positive row labels <=n. Let D be a Hall-deficient subfamily, A its complete union of hits in the window, so |A|<m. Every row has at least floor(H/d) hits. For H>=2 put

    Kappa = max(1, max_{1<=h<H} c_D(h)),
    k = floor(H/n).

Taking all hits as R_d in (1) gives the exact necessary inequality for every partition of A:

    Kappa sum_i |Delta_i|
       >= sum_{d in D} max(floor(H/d)-t,0)
       >= m max(k-t,0).

In particular, when t<k,

    (sum_i |Delta_i|)/|A| > (k-t)/Kappa.                     (3)

This uses the entire interval, not a selected sparse block, and includes composite directions. The exact row-dependent sum can improve the last bound if D contains smaller divisors. The weighted version (1) avoids replacing c_D by its worst value.

For H polynomial in n, Kappa<=max_{h<H} tau(h)=n^{o(1)} by the standard maximal order of the divisor function. Fix epsilon>0 and H=ceil(n^{1+epsilon}). For any fixed delta>0, every partition into t<=(1-delta)k parts of a deficient union must have weighted average positive-difference expansion > n^{epsilon-o(1)}:

    sum_i |Delta_i| / sum_i |A_i| > delta*k/Kappa.

Thus such a deficient union cannot be partitioned into that many pieces each having subpower difference doubling. More generally if pieces are covered by generalized arithmetic progressions of ranks r_i and parameter-box volumes V_i, then |Delta_i|<=2^{r_i} V_i (the full signed difference box has at most prod_j (2L_j-1) choices for side lengths L_j, regardless of properness). Hence sum_i 2^{r_i} V_i > m(k-t)/Kappa is necessary. In particular a cover by at most k/2 bounded-rank progressions with total box volume <= |A| n^{o(1)} is impossible. Likewise if each piece is contained in an interval of span s_i, then sum_i s_i >= m(k-t)/Kappa.

This excludes a class of structured exceptional unions without making any assumption about the shift m modulo the lcm. It does not show that every deficient union has a cover of this form. High additive doubling is compatible with many sparse subsets of an interval, so (3) alone does not eliminate arbitrary exceptional shifts.

## 3. Modular formulation, without a prime requirement

For a modulus q>max(n,(k-1)n), let A be a set of residues carrying k-term progressions of each direction d in D. Retain one progression per row. Its k indices represent distinct residues, since every nonzero index difference times d has absolute value below q.

Partition A into t sets A_i and now take Delta_i to be the set of positive integer h in [1,(k-1)n] for which some ordered pair (u,v) in A_i^2 satisfies v-u=h mod q. Define the sharper finite capacity

    c_{D,k}(h) = #{d in D : d divides h and 1<=h/d<k}.

For each row-color intersection subtract the point of least progression index, rather than the least residue representative. The resulting forward gaps h=(index difference)*d are distinct and in the specified range, with no wrap in h itself. The exact same triple-counting proof yields

    sum_i sum_{h in Delta_i} c_{D,k}(h) >= m max(k-t,0).       (4)

For D consisting of primes all at least k, c_{D,k}(h)<=1: two distinct such primes dividing h=jd would force j>=k. Consequently sum_i |Delta_i|>=m(k-t) in this prime regime, with no divisor-function loss. For all D, c_{D,k}(h)<=tau(h).

At any fixed natural-power budget j>=1 take positive alpha,beta with alpha+beta<1/j, k=ceil(n^alpha), b=ceil(n^beta), and q=1+nk. For sufficiently large n, (nkb+1)^j<=n^{j+1}. If a modular configuration has a partition with t<=k/2 and total positive-difference capacity sum_i |Delta_i|<=|A| n^{o(1)}, uniformly over the structured class under consideration, then (4) implies |D|<=|A| n^{-alpha+o(1)}, hence in particular |D|<=b|A|. This is a sufficient structured hypothesis for that budget, not a universal statement. The q choice is allowed by the exact registered child and does not require a field.

## 4. Finite audit

The independent small exhaustive audit below tests (1), its coarse bound, and (2) on the complete integer row hit systems for n<=4, H<=7, every offset modulo lcm(1,...,n), every nonempty row subfamily, and every labeled partition into 1, 2 or 3 colors. It is a computational sanity check of the inequality, not the proof of the general statement.

Run the following with Node.js:

~~~js
const lcm=(a,b)=>a*b/((function gcd(x,y){return y?gcd(y,x%y):x})(a,b));
let partitions=0,families=0,equalities=0,pairChecks=0;
for(let n=1;n<=4;n++){
 let P=1;for(let d=1;d<=n;d++)P=lcm(P,d);
 for(let H=1;H<=7;H++)for(let m=0;m<P;m++)for(let mask=1;mask<(1<<n);mask++){
  const D=Array.from({length:n},(_,i)=>i+1).filter(d=>mask&(1<<(d-1))),
    rows=D.map(d=>Array.from({length:H},(_,i)=>i+1).filter(y=>(m+y)%d===0)),
    U=[...new Set(rows.flat())].sort((a,b)=>a-b),ix=new Map(U.map((u,i)=>[u,i]));
  families++;
  for(let t=1;t<=3;t++)for(let c=0;c<t**U.length;c++){
   let code=c,cols=Array.from({length:t},()=>[]),col=[];
   for(let u of U){const i=code%t;code=Math.floor(code/t);cols[i].push(u);col.push(i)}
   const diffs=cols.map(A=>new Set(A.flatMap((x,i)=>A.slice(i+1).map(y=>y-x))));
   let cap=0,paircap=0;
   for(let i=0;i<t;i++){
    for(const h of diffs[i])cap+=D.filter(d=>h%d===0).length;
    for(let x=0;x<cols[i].length;x++)for(let y=x+1;y<cols[i].length;y++)
      paircap+=D.filter(d=>(cols[i][y]-cols[i][x])%d===0).length
   }
   let demand=0,pairdemand=0;
   for(const row of rows){
    let cnt=Array(t).fill(0);for(const y of row)cnt[col[ix.get(y)]]++;
    for(const v of cnt){demand+=Math.max(v-1,0);pairdemand+=v*(v-1)/2}
   }
   let coarse=rows.reduce((s,R)=>s+Math.max(0,R.length-t),0);
   if(cap<demand||demand<coarse||paircap<pairdemand)
     throw Error(JSON.stringify({n,H,m,D,cols,cap,demand,coarse,paircap,pairdemand}));
   partitions++;pairChecks++;if(cap===demand)equalities++;
  }
 }
}
console.log(JSON.stringify({nMax:4,widthMax:7,colorsMax:3,families,partitions,weightedEqualities:equalities,pairChecks,failures:0}));
~~~

Actual JS replay (same loops and predicates, executed before committing this note):

~~~json
{"nMax":4,"widthMax":7,"colorsMax":3,"families":1603,"partitions":464658,"weightedEqualities":88434,"pairChecks":464658,"failures":0}
~~~

The proof of (1) also covers empty individual rows (zero demand); the audit includes these boundary cases.

## 5. Canonical verification observation

At this research checkpoint the worker head was a8abbb9065d424701e97505bad69e6ccda317323 and the canonical main head observed was 96e8084fb63743d4fb2f18bce90ecd2bf82b4a29. The exact files were fetched in base64 at cdb6f41f57c4b776a665aaf9fe1552b2988fc8e1; an independent SHA-256 of the decoded bytes (implementation sanity-checked on the standard abc vector) gave:

- Reduction: 5450 bytes, blob 0a637cc3ddc6cbcbec3bee2b0c1ee1640ffd1738, SHA-256 549a30f9ac5e993948a94a11ebc0f1b10dc6fe7112821a8d533fa8a1f721435a.
- H1: 1619 bytes, blob 357703e196a185a4d45df1e4e04fdaa563b89f91, SHA-256 a8d9adce40b687fe650b5500aaa190a7a2f5a3ad87e65407e42bcaf2ad9271c4.

Jobs 47730461658 (official), 47730461659 (stock-h1), and 47731977092 (finite) were queued with no conclusion or artifacts. No stock acceptance is claimed and no submission was made. The exact-name ordinary PR search returned no results, but signed exact-path and lease checks must still be repeated before filing. MO489584 PR 193210 and the earlier exact-parent PR 206831 were both open and unmerged; neither had a verified merge to record. Existing claims are unchanged.
