# A higher marked prime sieves the critical Euler inverse-prime candidate

Let R=∏_p(1−1/p)^{B_p} with independent P(B_p=1)=1/p. Suppose the full law has bounded upper local density at a fixed x∈(0,1), namely P(|R−x|≤u)≤C_x u for all sufficiently small u. Fix 0<a<b, a bounded interval I, and 0<δ<1/2. As Q→∞, put H=Q². Then

    P(R∈x+I/H,
      some marked p∈[aQ,bQ],
      some marked q∈[Q^{1+δ},Q^{2−δ}])
       ≪_{a,b,δ,I,x} 1/(Q² log Q).                                  (1)

The theorem applies at every such real x and uses no ordinary-derivative asymptotic. At a finite positive derivative, the conditional probability of the two mark events given a fixed fine hit of positive window length is O(1/log Q). Previously the square-root cutoff argument showed that at most one point p/Q could remain in the weak limit. Formula (1) adds a void on the entire *open exponent interval* 1<log q/log Q<2 whenever such a point survives, on every fixed compact subinterval of these ranges. For x=3/4 the inverse prime tested below is an exact rational fractional-linear function of the other marked prime. No rationality hypothesis is required.

## Delete both marks

For large Q the ranges of p,q are disjoint. Bound the marked event by its ordered-pair count and apply the exact deletion identity twice, with factors 1/(p−1) and 1/(q−1). In a retained configuration with ratio r, the candidate hit must have

    r(1−1/q)(1−1/p) ∈ x+I/Q² .

Dropping the absence requirements at p and q only raises the upper bound. Necessarily r−x lies between fixed positive multiples of Q^{-1}: the removed critical factor contributes x/p+O_{a,b,x,I}(Q^{-2}+Q^{-1−δ}) to r−x. In particular

    T = r/(r−x) ≍ Q,      T>1,

uniformly for every retained configuration which could contribute. Its total unconditioned probability is O_{a,b,I,x}(1/Q) by the finite upper-density assumption for the full retained law. Deletion averages over this unconditioned law with the absence indicators originally in the integrand.

For fixed q, the ideal real value of p solving equality at x is

    V(q) = r(1−1/q)/[r(1−1/q)−x]
         = T(q−1)/(q−T) = T + T(T−1)/(q−T).                         (2)

For q in the present range and T≍Q the denominator q−T is positive and V(q)≍Q. The actual fine hit entails |p−V(q)|≤C_{a,b,I,x}. Indeed its discrepancy equals r(1−1/q)|1/p−1/V(q)|, where the positive multiplier is bounded below and p,V(q)≍Q. There are thus O_{a,b,I,x}(1) fixed shifts j to consider with p=⌊V(q)⌋+j. Each viable p costs O(1/Q) in odds.

## Uniform residue distribution on one q-dyad

Let U∈[Q^{1+δ}/2,Q^{2−δ}] and let J be a subinterval of [U,2U] obtained by clipping to the allowed q-range. Write w_q=(q−1)^{-1}, W_J=Σ_{q prime in J} w_q≪1/log U. There are constants κ,ε>0 depending only on δ such that, uniformly in the admissible T, J, integers j in a fixed bounded set, and d≤U^κ,

    Σ_{q prime in J: d | ⌊V(q)⌋+j} w_q = W_J/d + O(U^{-ε}/log U).   (3)

To verify uniformity, T²/U lies between U^{c_δ} and U^{C_δ} with c_δ>0. Shrink c_δ to absorb endpoint constants. For positive harmonics m≤U^v, d≤U^v with v sufficiently small, the oscillation scale A=(m/d)T(T−1)/U belongs to [U^{c_δ/2},U^{C_δ+1}]. The shifted reciprocal phase is m T(T−1)/[d(q−T)], up to an irrelevant constant. The proof of prime-reciprocal-exponential-sum.md (math-work commit 0a680484b5e60c0265a203ccd6ed739e0f70f72b, in research/math-fleet/workers/w28/runs/20261205T1649Z-derivative-gauge/) applies verbatim to its Vaughan blocks with the following direct phase checks.

For integers in a dyadic block L≍MN≍U and q=xy, expand

    1/(xy−T)=Σ_{l≥1} T^{l−1} x^{-l} y^{-l},     T/(xy)=o_δ(1).

At fixed y, the rth derivative in x of the phase has a fixed sign and size ≍_r A M^{-r}. The first term gives the lower bound and the convergent positive series with polynomial derivative factors gives the upper bound uniformly. For fixed y≠y' in [N,2N], the analogous derivative of the difference of the two phases has size ≍_r A (|y−y'|/N) M^{-r}. Indeed the first term again gives the lower bound and |y^{-l}−(y')^{-l}|≤l |y−y'| min(y,y')^{-l−1}, with every difference having the same sign. These are exactly the Type I and Type II derivative hypotheses of the stated lemma, including its near-diagonal treatment and incomplete product intervals. They imply

    |Σ_{q prime in J} w_q e(m V(q)/d)| ≪ U^{-g}/log U

for some g=g(δ)>0, uniformly in all the listed variables. The same sign-reversed bound holds for negative frequencies. The interval version is essential for the clipped end dyads. No short-interval prime-counting asymptotic at width Q^{-1} is used.

The divisibility test in (3) is a single interval of length 1/d for the fractional part of V(q)/d, namely [j'/d,(j'+1)/d) where j' is the residue −j modulo d. The unnormalized weighted Erdős–Turán discrepancy inequality truncated at ⌊U^v⌋ bounds the error by O(W_J/U^v+U^{-g}log U/log U). It applies to positive weighted atoms by the same trigonometric majorants at either closed or open endpoint. Thus (3) holds with κ=v and any fixed ε<min(v,g). Constants are independent of J; normalization by W_J is unnecessary.

## The upper-bound sieve

For completeness let z=U^u with fixed u>0 small enough that 2u<κ and 2u<ε. Sieve the candidate integers n(q)=⌊V(q)⌋+j by all primes ≤z. The standard one-dimensional Selberg upper bound for densities g(d)=1/d gives

    Σ_{q prime in J: gcd(n(q),∏_{l≤z, l prime}l)=1} w_q
       ≪ W_J/log z + U^{2u−ε}/log U
       ≪ 1/(log U)^2.                                                (4)

Here is an explicit justification for this use of the sieve. Use squarefree d≤z, λ_1=1, and majorize the indicator by (Σ_{d|n(q)}λ_d)^2. For
G(z)=Σ_{m≤z} μ(m)^2/φ(m)≫log z, take the Selberg minimizers

    λ_d= μ(d) [d/φ(d)] G_d(z/d)/G(z),
    G_d(t)=Σ_{m≤t,(m,d)=1} μ(m)^2/φ(m)

on squarefree d. Their absolute values are at most 1, since the disjoint terms m e with e|d sum to (d/φ(d))G_d(z/d) inside G(z). The main quadratic form Σ_{d,e}λ_d λ_e/[d,e] equals 1/G(z): use 1/[d,e]=(1/de)Σ_{l|(d,e)}φ(l); in the resulting square-sum the quantities Σ_{d:l|d}λ_d/d equal μ(l)/(φ(l)G(z)), by Möbius inversion. Finally G(z)≥Σ_{m≤z}μ(m)^2/m≫log z by the positive elementary density of squarefree integers. Every lcm in the error term is ≤z² and (3) applies, with at most z² terms of absolute coefficient ≤1. This proves (4). Because n(q)≍Q and u can be chosen less than 1/4, every n(q) that is actually prime is counted by the sifted sum. The argument can equivalently use a fixed primorial followed by its size tending to infinity for a qualitative o(h) bound.

For O(log Q) dyads with log U≍_δ log Q, summing (4) gives O(1/log Q) for all possible q odds, uniformly in the retained T. Multiply by the O(1/Q) p odds, the bounded number of choices of j, and the O(1/Q) coarse retained-gate probability. This proves (1).

**Remaining arithmetic.** The rate in (1) is consistent with the known h/log Q conditional bridging asymptotic on the narrower smoothing exponents. At a hypothetical derivative, (1) excludes an order-one critical-prime exception on any configuration carrying a mark at a fixed interior exponent strictly between 1 and 2 relative to Q. An exception in the void, and candidates depending only on lower prime factors there, remain possible. This proof supplies an upper-bound sieve, not an asymptotic for the primality of the actual candidate.