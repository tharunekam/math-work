# Order-adapted exposure and a Bennett lower-tail bound

Generation 9, ordinary mathematics. This strengthens the conservative finite local support-mean estimate of generation 8. It neither proves individual support positivity nor resolves the registered Sun conjecture.

## Theorem

Use the physical multiset of cells, primitive phase r mod 8, B,D comparable to log X, K comparable to (log X)^2, and offsets s<=X^eta for fixed 0<eta<1/2, as in bilinear-pointwise.md. Fix 0<delta<1. Let ell=log log X, y=(delta ell/4800)^3, T=sqrt(y). Instead of fixing a power cutoff z=(log X)^theta and bounded precisions, allow ANY real y<z<=min(B,D), and positive integer precisions e_p on the tail, subject to the single conductor condition

    sum_{p in J} e_p log p = o(log X).

As in clipped-local-lower-tail.md, let C consist of all inert primes p<=y and the inert primes y<p<=z with m_p=min(ord_p(9),ord_p(25))<=T, and J be the other inert primes <=z. Core precisions remain one. Put W0=8 prod_{p in C} p and W1=W0 prod_{p in J} p^{e_p}. (The condition includes, for example, bounded precisions and z=log X/log log X for sufficiently large X.)

Uniformly over EVERY primitive parent progression alpha modulo W0, the fraction of its refinements beta modulo W1 whose actual mean of H(n) on [X,2X) is below c_delta (log X)^(3/2-delta) is at most

    2 exp(-c'_delta ell^2 log log ell).                         (A)

Here c_delta,c'_delta>0 and the claim holds eventually along any conductor sequence satisfying the condition. The same bound times 1+O(W1/X) applies to the fraction of integers in the parent belonging to these refined classes. This improves the previous exponent ell^(3/2) sqrt(log ell) and removes its dependence on a fixed theta or a fixed cap on precision. The gain comes from controlling the PREFIX product rather than bounding every increment by the final product, and then applying a bounded-increment Bennett estimate rather than a small-parameter quadratic estimate.

## 1. Core and martingale

Reuse exactly the deterministic clipping from clipped-local-lower-tail.md sections 1-2. This proof uses only z<=min(B,D); bounded e_p and the particular choice z=(log X)^theta were not needed there. In particular log W0<=log 8+9y and there is a submultiset G=G(alpha) of at least K/2 cells, each of core weight >= C0 exp(-delta ell/2), where C0=prod_{p in C}(1+1/p)>=1. For p in J, let

    f_p=4(6 m_p^(-4/3)+p^(-3/4)).

The fraction of the original multiset colliding with any residue modulo p is <=f_p, by the unequal-order coset intersection and the actual physical rectangle factors (3)-(4) of order-coset-conservative-baseline.md. The fraction on G is <=2 f_p. This remains valid with repeated numerical offsets counted as distinct cells.

Choose beta uniformly among the refinements. CRT makes the residues modulo p^{e_p}, p in J, independent. The exact prime-power weights w_{p,e} from prime-power-support-mean.md satisfy 0<=w<=1+1/p, have mean 1 over the residue, and the loss L=(1+1/p)-w is supported on a collision modulo p. The conditional mean of L is 1/p. These statements hold at EVERY positive precision, with no uniformity in e needed beyond these exact identities.

Expose the tail primes in increasing order of m_p (break ties by increasing p). Let M_j be the average on G of the products of weights for the first j revealed primes. Then M_0=1 and M_j is a nonnegative martingale. At the next prime p, write F_s for the prior product at s, and P_j for the product of the (1+1/q) over the ALREADY revealed primes (the indexing j here counts the prior primes). Set Z=|G|^{-1} sum_{s in G} F_s L_s. The next increment is

    D=M_j/p-Z, E[Z|past]=M_j/p, 0<=Z<=4 P_j f_p.

As before, stop at the first absolute deviation >=1/2 from 1, holding the process constant after crossing. Before a live increment M_j<=3/2. Thus the absolute increment is <=4 P_j f_p+2/p, and its conditional variance is <=E[Z^2|past]<=6 P_j f_p/p. Stopped increments are zero. No independence across cells is invoked.

## 2. A uniform prefix-product estimate

At prime p being revealed, set m=m_p>T. Every already revealed q satisfies m_q<=m. The grouped-order divisibility in section 3 of order-coset-conservative-baseline.md gives the *global* budget

    sum_{q inert, q>3, m_q<=m} log q
       <= log(225) sum_{1<=h<=m} h <= 3 m(m+1).

In particular the sum is finite; this estimate does not restrict q by z or assume complete periods. Split the prefix primes q at m^2 (which exceeds y). For q<=m^2, the fixed-modulus Mertens product for inert primes gives

    prod_{y<q<=m^2, q=3 mod 4} (1+1/q)
         << sqrt(log(m^2)/log y).

This is the same standard fixed-modulus Mertens estimate used in the generation-8 proof; no new uniform-in-modulus analytic input. For q>m^2, use the budget and the monotonicity of q log q:

    log prod_{q in prefix, q>m^2} (1+1/q)
        <= sum 1/q <= 3m(m+1)/(m^2 log(m^2))
        = O(1/log m).

Multiplying the two estimates proves, uniformly for every prefix at the next prime p,

    P_j << sqrt(log(2m_p)/log y).                               (B)

The bound includes ties, since we used the entire set of primes of order <=m_p. Unlike the previous global product, (B) is O(1) at orders comparable to T, even if many very large primes occur in the eventual conductor.

Consequently, since m_p>T=sqrt(y), p>y, m_p<=p-1,

    P_j f_p << y^(-2/3).

Indeed m^(-4/3) sqrt(log(2m)/log y) is decreasing for m>=2, and at m=T it is O(y^(-2/3)); similarly p^(-3/4) sqrt(log(2p)/log y) <= O(y^(-3/4)). Hence every stopped increment has the deterministic absolute cap

    R=A y^(-2/3)                                               (C)

for an absolute A sufficiently large.

## 3. Total conditional variance

For q in a dyadic interval (Y,2Y] with Y>=y, the weighted order and prime sums of generation 4 give

    sum_{Y<q<=2Y, q inert} f_q/q << Y^(-2/3)/log Y.

To see this, multiply the summands by log q, use the bounds sum log(q)m_q^(-4/3)<=12(2Y)^(1/3) and sum log(q)q^(-3/4)<=12(2Y)^(1/4), then divide by Y log Y. In the same interval (B) implies P_j<<sqrt(log(4Y)/log y), since m_q<=q-1. Therefore the sum of deterministic conditional variance bounds is at most

    V0 = A' y^(-2/3)/log y                                     (D)

for an absolute A' sufficiently large. Indeed the dyadic contribution is << Y^(-2/3) sqrt(log(4Y)/log y)/log Y << Y^(-2/3)/log y; summing the geometric series gives (D). This argument is independent of the exposure order of prime SIZE, of the number of primes and of the chosen prime-power precisions. It is legitimate to sum by prime size after assigning the deterministic bound for each increment in the order exposure.

## 4. Bennett estimate, including stopping

For any centered real conditional increment D with |D|<=R and conditional second moment <=v, and any lambda>=0,

    E[exp(lambda D)|past]
        <= exp((v/R^2)(exp(lambda R)-1-lambda R)).

Proof: for x<=R, the identity exp(lambda x)-1-lambda x=x^2 lambda^2 int_0^1 (1-t) exp(lambda t x) dt shows the left-hand remainder is <= (x^2/R^2)(exp(lambda R)-1-lambda R). Take conditional expectations, then use 1+a<=exp(a). The identical inequality applies to -D. This proof requires no external concentration theorem.

Iterate along the stopped martingale, using the deterministic bounds with sum <=V0. For threshold a=1/2 and either sign, take lambda=R^(-1) log(1+aR/V0). Exponential Markov yields

    Pr(absolute terminal stopped deviation >=a)
      <= 2 exp(-(V0/R^2) [(1+aR/V0) log(1+aR/V0)-aR/V0])
      <= 2 exp(-(a/R) [log(1+aR/V0)-1]).

The latter inequality just drops the nonpositive term -(V0/R^2) log(1+aR/V0) in the exponent. Since R/V0=(A/A')log y, the bracket is >= (1/2)log log y eventually. In particular the probability of ANY crossing, hence also of M_final<1/2 for the unstopped process, is <=2 exp(-c y^(2/3) log log y). With y=(delta ell/4800)^3 this is <=2 exp(-c'_delta ell^2 log log ell) eventually. Empty J has M_final=1 and is trivial.

## 5. Mean transfer and scope

The core clipping gives pointwise in the refinement

    U_W1(beta) >= C0 exp(-delta ell/2) |G| M_final.

Off the exceptional set this is >= K (log X)^(-delta/2)/4. Our conductor condition and the proved core bound give log W1=o(log X), hence W1<=X^(1/5) eventually. Thus the exact non-reduced prime-power progression formula (1) of prime-power-support-mean.md applies at W1, even for nonuniform and growing e_p. Its relative error tends to zero uniformly in the progression, so the actual mean of H on a good refinement is >= a positive constant times K(log X)^(-1/2-delta/2), and hence eventually >= c_delta (log X)^(3/2-delta). Class size normalization is exactly the same as in generation 8: each child has X/W1+O(1) integers and the parent has X/W0+O(1).

The result is a stronger lower-tail estimate at a more flexible conductor, without hypothesized independence of offsets or regular primes. It does NOT bound H(n) from below at an individual input. It still has squarefree core precision, and even the improved exceptional exponent is o(log X). A zero at a single integer is not eliminated. The uniform actual lower-deviation estimate (or joint central-box intersection), effective threshold and finite bridge remain unproved. The ten checked Lean declarations are unchanged; no new Lean acceptance, root proof/disproof or submission is claimed.
