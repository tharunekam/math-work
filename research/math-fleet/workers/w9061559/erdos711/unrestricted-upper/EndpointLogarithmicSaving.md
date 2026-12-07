# The endpoint logarithmic saving for true distinct multiples

## Theorem (written proof)

There is an absolute constant C such that every interval of ceil(C n^(4/3)/(log(2n))^(1/3)) consecutive integer slots admits distinct representatives of the multiples of 1,...,n. The offset is arbitrary. This sharpens InverseLogarithmicGain.md by removing the fixed loss in the logarithmic exponent. It has the same upper scale as the prime-only theorem of Chen–Korsky. It does not establish the near-linear prize conjecture, the original budgets j>=4, or arbitrary-phase modular j=3. No historical priority or formal verdict is claimed.

The new ingredients are a relative sieve for the period set, including in residue classes of complementary slopes, and a decreasing prime-window decomposition. The costs of all the windows form a geometric sum. Only the marking step needs true multiples; the relative sparse bound by itself also applies to arbitrary phases.

We use the actual two-site fibre inequality (2), the midpoint estimate (3), and complementary-divisor estimate (5) of UniformFourThirds.md, and reproduce the necessary modified Fourier estimate from InverseLogarithmicGain.md below. Write S(e)=sum_{d|e}1/d, tau(e) for the divisor count, and D(l)=prod_{p|l}(1-1/p)^(-1); D(l)<=zeta(2) S(l) since S(l)>=prod_{p|l}(1+1/p). All implied constants are absolute unless a fixed integer moment is indicated. We use the standard Mertens estimates prod_{p<=y}(1-1/p) asymp 1/log y and sum_{p<=y} log(p)/p=O(log y), and the reciprocal-prime estimate sum_{p<=y}1/p=O(1+log log y) (see the same Mertens antecedent as the preceding note). Small bounded X can be absorbed in an absolute constant.

## 1. Uniform relative upper sieve

Fix a sufficiently small positive absolute delta (delta<=1/100, and smaller than 1/(40 C0) where sum_{p<=Y}log(p)/p<=C0 log Y). Set Y=X^delta. For 2<=z<=Y put
    R(z)={positive integers with no prime divisor in (z,Y]},
    v(z)=prod_{z<p<=Y}(1-1/p),  M=X v(z).
Uniformly, v(z) asymp log(z)/log(X) with constants allowed to depend on the one fixed delta. For any progression of Z consecutive indices and step l, Z>=X^(1/2), the number of terms belonging to R(z) (or satisfying the same nondivisibility condition for signed terms) is
    O(Z v(z) D(l)).                                                   (S)
If a forbidden prime divides both the step and the first term, there are zero such terms. Otherwise discard the forbidden primes dividing l, and denote the remaining set of primes by P. Its product density V satisfies V<=v(z)D(l), and V>=v(z). For every squarefree d supported on P the indices whose term is divisible by d form exactly one residue class modulo d, giving Z/d+O(1) terms uniformly in the first term.

Here is a direct proof of the sieve bound, so no uniformity of a quoted sieve is needed. Let Q=floor(X^(1/10)), A={squarefree d<=Q supported on P}, and G=sum_{d in A}1/phi(d). Put y_r=mu(r)/(phi(r)G) for r in A and define
    lambda_d/d = sum_{r in A, d|r} mu(r/d)y_r   (d in A).
By divisor inversion sum_{d in A:r|d}lambda_d/d=y_r. In particular lambda_1=1, and |lambda_d|<=d since sum_{r in A}|y_r|=1. The indicator of avoiding P is bounded above by (sum_{d in A:d|term} lambda_d)^2: on a surviving term the inner sum is exactly one, otherwise its square is nonnegative. Summing and expanding gives Z times the quadratic form sum_{d,e}lambda_d lambda_e/[d,e] plus O((sum|lambda_d|)^2)=O(Q^4). Since gcd(d,e)=sum_{r|d,e}phi(r), this quadratic form is exactly sum_r phi(r)y_r^2=1/G.

The total weight of all squarefree products of P with weight 1/phi(d) equals V^(-1). Normalize these weights to a probability distribution. Each prime p is included independently with probability 1/p, so E(log d)=sum_{p in P}log(p)/p<=C0 log Y. By the choice of delta and Markov, at least half the mass is on d<=Q for all sufficiently large X. Hence G>=1/(2V). The error Q^4<=X^(2/5) is O(Z v(z)) because Z>=X^(1/2) and v(z)>>1/log X. This proves (S) with one constant for all z,l and all progressions of the stated size. The finite verifier checks the exact inversion, diagonal quadratic, direct lcm form and pointwise majorant.

In particular, for h<=sqrt X,
    #{e<=X:e in R(z),h|e} <= C M/h.                                (S1)
If h itself has a forbidden prime the count is zero; otherwise write e=h a, and a must avoid all forbidden primes. The bound follows by (S) for floor(X/h) consecutive indices; a harmless factor or changing sqrt X by a factor two handles the integer rounding. For h>sqrt X use the trivial X/h bound.

## 2. Relative divisor moments and sparse families

For every fixed positive integer t, uniformly in z,
    sum_{e<=X,e in R} S(e)^t <<_t M,
    sum_{e,f<=X,e,f in R} tau(gcd(e,f))^t <<_t M^2.                  (M1)
To prove the first, expand the t reciprocal-divisor factors and group by their lcm h. For h<=sqrt X use (S1). The convergent full sum divided by M is bounded by zeta(1+1/t)^t since lcm(a1,...,at)>=(a1...at)^(1/t). For h>sqrt X, use X/h and 1/h<=X^(-1/4)/sqrt(h); the contribution is at most X^(3/4) zeta(1+1/(2t))^t=o(M). For the second group by actual gcd h, and bound the number of pairs by the square of the number of its multiples in R. The small h part is at most C M^2 sum_h tau(h)^t/h^2. The tail h>sqrt X is at most X^(7/4) sum_h tau(h)^t/h^(3/2)=o(M^2). Both sums converge: tau(h)^t<=d_{2^t}(h) as in UniformFourThirds.md, with Dirichlet series zeta(s)^(2^t) for s>1. (M1) follows.

Let D be m distinct periods in R(z) intersected with (X/2,X], and one even-length L progression for each. Suppose they lie in XL slots and their union has at most m sites. By the local midpoint and complementary-divisor bounds in UniformFourThirds.md, writing A0=m^(-1)sum_{e in D} S(e) and B(e,f)=S(e)tau(gcd(e,f)), we have
    m L^3 << A0 (m^2 + sum_{e,f in D} B(e,f)).
The constant absorbs small L. By (M1) and Hölder, A0<< (M/m)^(1/4). Moreover sum_{e,f in R,e,f<=X}B(e,f)^8<<M^2: Cauchy–Schwarz reduces it to the 16th moments in (M1), using |R intersect [1,X]|<<M. Hence sum_{e,f in D} B(e,f)<<m^2(M/m)^(1/4). The diagonal m^2 is absorbed since m<<M. We obtain the relative sparse estimate
    L^3 << sqrt(M m) <= C M.                                      (M2)
This part uses no true-multiples assumption and does not require the starting point to have any bounded height. In particular at a bounded z the entire relative period family has a uniform arbitrary-phase matching width O(X^(4/3)/(log X)^(1/3)) in its dyadic block.

## 3. Relative marked endpoint energy

Retain the above family, now with true multiples. Assume X^(3/10)<=L<<X^(1/3); outside the lower range the estimates needed below follow immediately, and the upper range follows from UniformFourThirds.md under the deficient-union assumption. Let V be the sites of degree at least L/K for a fixed absolute K. For any prime q<=z define M_d(b)=#{u in V:u=b mod d} and
    E_q = sum_{d in D:q|d} sum_{b mod d:q|b} M_d(b)^2.
We claim
    E_q <<_K M^2 [1/q^2 + (log(2L))^9/L].                          (E)

For the diagonal, count d divisible by q using (S1), and count u in V divisible by q by averaging their at least L/K row incidences. In an e row the count is <=1+L gcd(e,q)/q, and (S1) gives sum_{e<=X,e in R}gcd(e,q)<<M (because q is prime). Thus the diagonal is O_K(M^2[1/(qL)+1/q^2]).

For the off-diagonal, charge each ordered pair of distinct endpoints u,v to the at least (L/K)^2 pairs of actual rows containing them. The charged sum weights each by the number of d in the band with q|d and d|v-u; enlarging the eligible d to all in the band only increases the sum. Write k=|v-u|/d<=2L, and fix k and the sign. Partition the index in the f row into blocks of length k, at most 1+L/k blocks. The strip kX/2<|v-u|<=kX restricts the index in the e row to an interval of O(k) positions per block. This uses e,f>X/2; the interval may depend on both slopes and starts. Let h=gcd(e,q), g=gcd(f,q). Requiring q|v,u compresses their indices into intervals of lengths at most U1=C(1+kh/q), U2=C(1+kg/q); if a class does not exist there is no contribution. In compressed coordinates, the congruence kq|v-u is
    (e/h)i'-(f/g)j' = c mod k.
For a character of order l|k the interval geometric sum has modulus <=min(U,1/(2||a e'/l||)), with value U at integral frequency, where e'=e/h and a is a unit modulo l. This estimate is independent of the interval's start or the other slope. The slope e' avoids the forbidden primes. In every residue class modulo l its possible count is
    O( X v(z) D(l)/(h l)) = O(M D(l)/(h l)),
by (S), since X/(h l)>>X^(1-delta-1/3)>X^(1/2) for large X. Using floor or ceiling affects only the absolute constant. Summing the reciprocal-distance bounds over the residues (multiplication by a permutes them) gives total O((M/h) D(l)[U/l+log(2l)]). The same bound holds for f/g. For l=1 the zero-frequency bound is included. Taking absolute values in character orthogonality eliminates the translation c, and bounding the two interval sums independently eliminates their slope-dependent lengths and starts.

There are phi(l) characters of order l. Multiplying the bounds, summing and dividing by k shows that the sum of congruence counts over slopes for this box and stratum is at most a constant times
    (M^2/(hg)) D(k)^2 [
       (U1 U2/k) S(k) + ((U1+U2)/k) tau(k) log(2k) + log(2k)^2].
Here D(l)<=D(k), sum_{l|k}phi(l)/l^2<=S(k), and the other character sums use phi(l)<=l and sum_{l|k}phi(l)=k. After the hg division the first coefficient is O(k/q^2+1/q+1/k); the second is O(1). There are just four possible strata h,g in {1,q}. Summing both signs and 1+L/k boxes over k<=2L gives
    O(M^2 [L^2/q^2 + L log(2L)^9]).
For detail, D(k)^2 S(k)<<S(k)^3 has bounded average by the unrestricted reciprocal-divisor moment (UniformFourThirds.md (6)); thus the k/q^2 term is O(L^2/q^2) and the 1/q and 1/k terms cost O(L log(2L)^2). The other terms use D(k)^2 tau(k)<<tau(k)^3<=d_8(k) and D(k)^2<<tau(k)^2<=d_4(k). For r fixed, sum_{k<=N}d_r(k)<=N(1+log N)^(r-1) and sum_{k<=N}d_r(k)/k<=(1+log N)^r by expanding the ordered factorization sums. With the 1+L/k box factor and log(2k) this yields the exponent 9; the last term with log^2 needs at most exponent 6. Multiplying by (K/L)^2 proves (E). All factors from the sieve in character moduli are therefore averaged rather than bounded by their worst values. This is the important difference from simply substituting a density into the old energy estimate.

## 4. One prime window

Put w=log z and restrict to w>=W, for a sufficiently large absolute constant W. Let z'=w^14, so 2<=z'<z and log z'<=w/2. Suppose every period in D subset R(z) has at least one prime divisor in (z',z]. Fix one such prime p(e) deterministically for every row. We show the uniform local bound
    |union|<=m implies L^3 << M/w^2 << X/(w log X).                 (W)
For m<=M/w^4 it follows from (M2). For L<X^(3/10) it holds since w<=log X. Assume the remaining ranges. In particular A0<<w by the fourth moment and m>=M/w^4.

Let omega(t) count primes in (z',z] dividing the integer t, with zero divisible by all of them. The relative sieve (S1) gives
    sum_{e in D}omega(e) <= C M sum_{p<=z}1/p << M(1+log w).
For each row its multipliers j run over L consecutive signed integers; the mean of omega(j) is at most sum_{p<=z}1/p+Y/L, uniformly in the start. Since omega(ej)<=omega(e)+omega(j), the mean of omega(u) over the mL row-site incidences is O(w^4(1+log w))=O(w^5). Choose T=ceil(C1 w^5), with absolute C1 sufficiently large. At most mL/100 incidences have omega(u)>T by Markov. Sites of degree less than L/K account for at most mL/K incidences. At each remaining site u of degree h, the h rows can be bucketed by their assigned prime p(e); since the rows contain genuine multiples, there are at most omega(u)<=T possible buckets. Buckets of size below h/(2T) contain at most h/2 rows in total. Thus a positive absolute fraction of the mL middle-row/site incidences lies in a bucket with at least h/(2T) rows. As h>=L/K>>T uniformly for large X, each such middle row has at least h/(4T) other rows with the same label through u.

For each such incidence (e,u), choose w0 distinct from u in the same row with the same index parity, and x=(u+w0)/2. There are L/2-1 choices. Prune when x or w0 has degree below L/K, losing at most 2mL^2/K triples. Prune also if r(u,w0), the actual number of rows containing both endpoints, exceeds C2 A0. The actual-fibre second moment from UniformFourThirds.md bounds this loss by 33mL^2/C2. Choose K then C2 sufficiently large absolute constants; a positive fraction of mL^2 triples remains. Select d different from e in the same label bucket at u. The number of resulting marked paths is >>mL^3/T.

A path maps to (p(e),d,x,w0), recovering u=2x-w0; its fibre has size <=C2 A0. Both endpoints are divisible by q=p(e)=p(d) and w0=2x mod d because u is a genuine multiple of d. For each q,d the number of possible endpoint pairs is bounded by sqrt(2) sum_{b:q|b}M_d(b)^2 by Cauchy–Schwarz and the at-most-two-to-one doubling map on residue classes divisible by q. Therefore
    m L^3/T << A0 sum_{z'<q<=z,q prime} E_q
       << A0 M^2 [1/z' + Y log(2L)^9/L].
The first sum uses sum_{q>z'}q^(-2)<=O(1/z') over all integers; the second simply uses at most Y labels. Since T<<w^5, A0<<w and M/m<=w^4, this yields
    L^3 << M w^10 [w^(-14) + Y log(2L)^9/L] << M/w^2,
uniformly because w<=log X, L>=X^(3/10) and Y=X^delta. This proves (W). No prime-support tail estimate at a fixed typical fraction of log log X is needed.

## 5. Sum the decreasing windows; no iterated-logarithm loss

For each dyadic band (X/2,X] start at z0=Y. As long as log z_i>=W, put z_{i+1}=(log z_i)^14. Stop at z_t with log z_t<W. The sequence stays >=2 and log z_{i+1}<= (log z_i)/2. Partition the band into C_i=R(z_i) minus R(z_{i+1}) for i<t, and R(z_t). These sets partition all positive periods in the band because R(Y) is all positive integers and the sets are nested. Each member of C_i has an assigned prime in (z_{i+1},z_i]. If Y is already below the stopping threshold use just the final family.

Allocate disjoint intervals of XL_i slots to the groups in this partition. For C_i take even L_i>=4 with cube strictly larger than the uniform bound C X/(log X log z_i) in (W), and for the final family take even L_t with cube > C' X/log X, by (M2) and log z_t<W. Every period e<=X has at least L_i consecutive multiples in its allocated interval. A Hall-deficient subfamily of any group contradicts the corresponding bound. Thus every group admits distinct representatives in its own block. Since the log z_i decrease at least geometrically, sum_{i<t}(log z_i)^(-1/3) is bounded by an absolute geometric series, summing backwards from log z_{t-1}>=W. The number of windows is O(1+log log X), so the rounding overhead is O(log log X) in the sum of L_i, dominated by (X/log X)^(1/3). Altogether the band uses O(X^(4/3)/(log X)^(1/3)) slots with an absolute constant, at every offset.

Finally allocate separate blocks to the dyadic bands X=1,2,4,...,2^ceil(log2 n), treating bounded bands by a fixed constant. Summing the band lengths gives O(n^(4/3)/(log(2n))^(1/3)): for X>=sqrt n the logs are comparable and the powers sum geometrically; below sqrt n the geometric power sum is negligible. The last integer slot is strictly inside the open interval after adding one to its length. This proves the theorem with no fixed loss in the logarithmic exponent. In particular the original j=3 assertion remains true, but the argument does not apply to independently phased general modular progressions because omega(u) need not contain their assigned prime labels. The unrestricted exponent and prize remain open.

## Verification and antecedents

This is a written proof building on the earlier branch's actual-fibre, complementary-divisor and marked-congruence estimates and classical Mertens estimates, not a native Lean check. The exact finite audit below checks new Selberg inversion, pointwise majorant, direct lcm and diagonal forms, and one-label marked paths including signed and very large offsets. It does not verify the asymptotic constants or prove the Fourier inequalities by computation. It is an internal mathematical advance, not a claim of external review or historical novelty. The independently accepted canonical reduction and H1 are separate from this theorem.

### Executable audit source

Extract the following block to `check_endpoint_sieve.js` and run `node check_endpoint_sieve.js`.

```js
"use strict";
function audit(){
  "use strict";
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const mod=(a,b)=>((a%b)+b)%b;
  const floor=(a,b)=>(a-mod(a,b))/b;
  const check=(b,s)=>{if(!b)throw Error(s)};
  let sieveCases=0,diagonalTerms=0,lcmTerms=0,progressions=0,integers=0,majorized=0,controls=0;
  const primes=[2n,3n,5n,7n,11n,13n,17n,19n];
  for(const P of [primes,primes.slice(2),primes.slice(4),[3n,11n,19n],[]]){
    for(const R of [1n,5n,11n,23n,41n,90n,180n]){
      const all=[{d:1n,phi:1n,mu:1n}];
      for(const p of P)for(const a of all.slice())all.push({d:a.d*p,phi:a.phi*(p-1n),mu:-a.mu});
      const A=all.filter(a=>a.d<=R);
      const C=A.reduce((a,b)=>lcm(a,b.phi),1n),G=A.reduce((a,b)=>a+C/b.phi,0n);
      const byD=new Map(all.map(a=>[a.d,a]));
      const N=new Map(A.map(a=>[a.d,a.d*A.filter(r=>r.d%a.d===0n).reduce((s,r)=>s+byD.get(r.d/a.d).mu*r.mu*(C/r.phi),0n)]));
      check(N.get(1n)===G,"normalization");
      for(const a of A)check((N.get(a.d)<0n?-N.get(a.d):N.get(a.d))<=a.d*G,"weight bound");
      let diagonal=0n;
      for(const r of A){let y=0n;for(const d of A)if(d.d%r.d===0n)y+=N.get(d.d)/d.d;
        check(y===r.mu*C/r.phi,"Möbius inversion");diagonal+=r.phi*y*y;diagonalTerms++}
      check(diagonal===C*G,"diagonal quadratic");
      const product=P.reduce((a,b)=>a*b,1n);let raw=0n;
      for(const d of A)for(const e of A){raw+=N.get(d.d)*N.get(e.d)*(product/lcm(d.d,e.d));lcmTerms++}
      check(raw===product*C*G,"direct lcm quadratic");
      for(const start of [-31n,0n,29n,10n**35n+17n])for(const step of [1n,23n,29n]){
        let total=0n,count=0n;
        for(let j=0n;j<61n;j++){
          const x=start+j*step;let v=0n;
          for(const d of A)if(x%d.d===0n)v+=N.get(d.d);
          total+=v*v;integers++;
          if(P.every(p=>x%p!==0n)){check(v===G,"sieve majorant");count++;majorized++}
        }
        check(total>=count*G*G,"nonnegative majorant");
        progressions++;
      }
      try{check(N.get(1n)+1n===G,"mutated normalization")}catch(e){controls++}
      sieveCases++;
    }
  }
  let families=0,incidences=0,groupChecks=0,denseGroups=0,paths=0,fibreChecks=0,energyChecks=0,largeOffsets=0;
  for(const X of [60,100,180])for(const L of [6,10,14])for(const start of [-4000n,-1n,0n,25200n,10n**35n+19n]){
    const labels=[3n,5n,7n,11n,13n], D=[];
    for(let e=BigInt(Math.floor(X/2)+1);e<=BigInt(X);e++){
      const p=labels.find(p=>e%p===0n);if(p!==undefined)D.push({e,p,row:Array.from({length:L},(_,j)=>e*(floor(start,e)+1n+BigInt(j)))});
    }
    if(start>10n**30n)largeOffsets++;
    const site=new Map(), rowSets=new Map();
    for(const d of D){rowSets.set(d.e,new Set(d.row));for(const u of d.row){if(!site.has(u))site.set(u,[]);site.get(u).push(d);incidences++}}
    const V=new Set([...site].filter(([u,g])=>g.length>=2).map(([u])=>u));
    const fibres=new Map();
    for(const u of V){
      const group=site.get(u),h=group.length, buckets=new Map();
      for(const d of group){if(!buckets.has(d.p))buckets.set(d.p,[]);buckets.get(d.p).push(d)}
      const T=labels.filter(p=>u%p===0n).length;check(buckets.size<=T,"support bound");
      const large=[...buckets.values()].filter(g=>2*T*g.length>=h);
      check(2*large.reduce((s,g)=>s+g.length,0)>=h,"large group count");groupChecks++;
      if(h>=4*T)for(const g of large){check(4*T*(g.length-1)>=h,"partner count");denseGroups++}
      for(const g of large)for(const e of g){
        const i=e.row.indexOf(u);
        for(let j=i%2;j<L;j+=2)if(j!==i){
          const w=e.row[j],x=(u+w)/2n;if(!V.has(w)||!V.has(x))continue;
          for(const d of g)if(d.e!==e.e){
            check(x%e.p===0n&&w%e.p===0n&&d.e%e.p===0n&&mod(w-2n*x,d.e)===0n,"marked path");
            const key=[e.p,d.e,x,w].join(",");
            const a=fibres.get(key)||{u,w,n:0};a.n++;fibres.set(key,a);paths++;
          }
        }
      }
    }
    for(const a of fibres.values()){check(a.n<=D.filter(d=>rowSets.get(d.e).has(a.u)&&rowSets.get(d.e).has(a.w)).length,"actual fibre");fibreChecks++}
    for(const p of labels)for(const d of D.filter(d=>d.e%p===0n)){
      const C=new Map();for(const u of V)if(u%p===0n){const b=mod(u,d.e);C.set(b,(C.get(b)||0n)+1n)}
      let E=0n,J=0n;for(const [b,c] of C){E+=c*c;J+=c*(C.get(mod(2n*b,d.e))||0n)}
      check(J*J<=2n*E*E,"doubling fibre energy");energyChecks++;
    }
    families++;
  }
  check(paths>0&&denseGroups>0&&controls===sieveCases,"nonvacuous controls");
  return {sieveCases,diagonalTerms,lcmTerms,progressions,integers,majorized,negativeNormalizationControls:controls,families,incidences,groupChecks,denseGroups,paths,fibreChecks,energyChecks,largeOffsets};
}
console.log(JSON.stringify(audit(),null,2));
```

### Exact audit output

```json
{
  "sieveCases": 35,
  "diagonalTerms": 237,
  "lcmTerms": 4657,
  "progressions": 420,
  "integers": 25620,
  "majorized": 15267,
  "negativeNormalizationControls": 35,
  "families": 45,
  "incidences": 15300,
  "groupChecks": 3014,
  "denseGroups": 33,
  "paths": 24717,
  "fibreChecks": 22532,
  "energyChecks": 2160,
  "largeOffsets": 9
}
```
