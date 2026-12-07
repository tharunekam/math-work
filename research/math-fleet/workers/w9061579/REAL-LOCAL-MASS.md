# A logarithmically divergent weighted count of local coincidences

Let T(n)=n(n+1)/2, let D give the ordinary integer of successive unsigned decimal differences and put g(n)=2/√(8D(T(n))+1). This is the derivative of the inverse triangular function at the difference value, so it measures the local spacing between triangular outputs. At a fixed modulus M put r_M(z)=½·#{j mod 2M:T(j)≡z mod M}. The factor ½ normalizes the mean of r_M over uniform z to one.

**Theorem.** For M=10^k m, k≥1 and gcd(m,10)=1,

    lim_{N→∞} (1/log₁₀ N) Σ_{1≤n≤N} g(n) r_M(D(T(n))) = A·10^k p_k,

where p_k is the [independent-index decimal collision probability](PAIR-DENSITY.md) and A is the real integral below. The right side is independent of the coprime factor m. In particular the successive limits N→∞ then k→∞ yield a positive constant in the interval

    12.4101890021 < A C < 12.4101892664.

This limit counts modulus matches with a spacing weight. Taking a modulus fixed before sending N to infinity is essential. A lower bound for the number of exact integer equalities does not follow.

## Real contribution of a decade

For positive real x with nonterminating decimal expansion let Φ(x) be the number obtained by placing each adjacent unsigned digit difference at the position of the lower input digit. Begin with significant digits, excluding leading zeros, and include all successive positions. At terminating values take the expansion ending in zeros. The choice at those countably many points is immaterial for integration. For u=10^s and n/u→t∈[1,10], T(n)/u²→t²/2. Every fixed set of its leading digits stabilizes at each nonterminating t²/2. Therefore D(T(n))/u²→Φ(t²/2) at every such point. The omitted lower edge into the infinite zero tail is at most 9/10 in the unscaled integer.

The singular points of the integrand lie at constant-digit decimal streams, including their one-sided limits at scale boundaries. There are finitely many in the compact range 1/2≤t²/2≤50. The [W125 repdigit bound](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/growth/EFFECTIVE_GROWTH.md) gives |T(n)−R|≤10D(T(n)) for the repdigit R of the same length and leading digit. Relate n to the real solution of T(r)=R. At integer distance h≥2 from this center or in a shell of that size, |T(n)−R|≫u h on this decade. Thus summing over distance ≤ηu outside O(1) central indices contributes O(√η) to Σg. Each central index contributes o(1) since D(T(n))→∞ with n, also in the cited effective-growth theorem. Replacing these finite centers by the scaled limiting centers changes the O(1) exceptional intervals by only a fixed amount. The corresponding limiting singularities are integrable, by the same distance estimate scaled to real x. Away from these points the step functions defined by n=floor(ut) are uniformly bounded after multiplication by u, and converge almost everywhere. Dominated convergence supplies the decade limit. Endpoints with dual representations are included in the discarded neighborhoods when appropriate.

Consequently Σ_{u≤n<10u} g(n) tends to ∫₁¹⁰ dt/√(2Φ(t²/2)). Substitute x=t²/2 and use Φ(10x)=10Φ(x) except at immaterial endpoints. The integration range in x spans two decades and the measure dx/√(xΦ(x)) is invariant under multiplication by ten. Hence the last integral is

    A = ∫₁¹⁰ dx/√(xΦ(x)).

## Local weights

At fixed M the nonnegative multiplier r_M is bounded. Partitions of the t-interval into finitely many subintervals have the same limiting r_M average in each: the relevant low decimal digits of T(n) depend only on n modulo 2·10^(k+1), and [W125's distribution theorem](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/distribution/DISTRIBUTION.md) makes D(T(n)) uniform modulo m in each such index progression. Subtract the two prefix asymptotics to obtain the assertion for scaled intervals of fixed positive length. Averaging also over j mod 2M gives mean M·Pr(D(T(n))≡T(j) mod M)=10^k p_k: the coprime congruence contributes 1/m conditional on both j and the decimal constraint. For a bounded Riemann-integrable truncation of the real weight, interval partitions now give its integral times this mean. Replacing scaled g by the truncation outside the singular neighborhoods costs o(1) in mean, by bounded convergence applied to the piecewise-constant mesh of 1/u intervals. The singular contribution is O_M(√η)+o(1) by the preceding bounds. Let η decrease to zero. Cesàro averaging over decades proves the stated limit; the incomplete final decade contributes O_M(1) by nonnegativity. The [local-factor enclosure](LOCAL-FACTOR.md) gives the limit of 10^k p_k and the bounds for C.

## Certified integral

The interval 10.551946352188091776≤A≤10.551946362961187296 follows from 16,290,000 decimal cells with exact integer outward rounding. In a cell specified by a decimal prefix i with k fractional digits, write x=(i+u)/10^k and Φ(x)=(d+v)/10^k, where d is the known difference integer and the remaining uniform fractional digits determine u and v in [0,1]. If b is the last known input digit, then E[u]=1/2 and E[v]=(3Σ_{h=0}^9|b−h|+11)/300. This uses the mean 33/10 of the absolute difference of two independent uniform digits. The cell integral equals the expectation of [(i+u)(d+v)]^(−1/2).

For d>0 the tangent plane at (i,d) underestimates this function since its Hessian is positive definite. Relative to (id)^(−1/2) the integrated tangent is 1−1/(4i)−E[v]/(2d). Taylor's formula bounds the positive remainder by 3/(8i²)+1/(4id)+3/(8d²) relative to the same factor, since all second derivatives decrease in both arguments. A zero-difference prefix contains just one repdigit limit r (possibly at its endpoint). The bound |x−r|≤10Φ(x) gives a cell upper bound √(80/i) by integration from both sides; the cell's trivial lower bound is 1/√(i+1). The program uses floating point only to seed integer square roots: all bounds are corrected with exact comparisons. The final product enclosure uses the independently certified bounds for C.

Save the following as `real-local.js` and run `node real-local.js`.

```javascript
function archAdaptive(K=1000,maxDepth=14){
 const S=10n**18n,N=S*S;
 function reciprocal(p){let q=BigInt(Math.floor(Number(S)/Math.sqrt(Number(p))));while(q*q*p>N)q--;while((q+1n)*(q+1n)*p<=N)q++;return q;}
 function zeroUpper(i){let q=BigInt(Math.ceil(Math.sqrt(80/Number(i))*Number(S)));while(q*q*i<80n*N)q++;while(q>0n&&(q-1n)*(q-1n)*i>=80n*N)q--;return q;}
 let lo=0n,hi=0n,leaf=0,zeros=0;
 function tree(i,d,last,depth){
    if(depth===maxDepth || (depth>=3&&d>=BigInt(K))){
      leaf++;if(d===0n){zeros++;lo+=reciprocal(i+1n);hi+=zeroUpper(i);return;}
      let sum=0;for(let digit=0;digit<10;digit++)sum+=Math.abs(last-digit);
      const m=BigInt(3*sum+11), ii=i*i,dd=d*d, den=2400n*ii*dd;
      const lnum=den-600n*i*dd-4n*m*ii*d;
      if(lnum<0n)throw Error("Taylor lower bound outside its range");
      const unum=lnum+900n*(ii+dd)+600n*i*d;
      const q=reciprocal(i*d);
      lo+=(q*lnum)/den;hi+=((q+1n)*unum+den-1n)/den;return;
    }
    for(let u=0;u<10;u++)tree(i*10n+BigInt(u),10n*d+BigInt(Math.abs(last-u)),u,depth+1);
 }
 for(let b=1;b<=9;b++)tree(BigInt(b),0n,b,0);
 if(zeros!==9)throw Error("singular count");
 function fmt(q){return q/S+"."+String(q%S).padStart(18,"0");}
 return {minDifference:K,maxDepth,leaves:leaf,zeroLeaves:zeros,lower:fmt(lo),upper:fmt(hi)};
}
if(require.main===module)process.stdout.write(JSON.stringify(archAdaptive(10000,24),null,2)+"\n");
```
