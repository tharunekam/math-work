# A high-order separated-frequency sieve for individually biased vertices

Let A be an ordinary B₃ row of diameter R. For K pairwise coprime moduli qⱼ≥2 choose independent unit multipliers and cyclic intervals Iⱼ, and write gⱼ(x)=1_{uⱼx∈Iⱼ}−|Iⱼ|/qⱼ. Let E be the sites for which |Σⱼgⱼ(x)|≥εK. For an integer 1≤r≤ε²K/8 let Q bound every r-fold product of these moduli. Then

    |E|³ binom(K,r) (ε⁶/248832)ʳ ≤ 48(Q²+6πR).                               (1)

There is no common pattern of passed or failed tests imposed on E. Only each site's total discrepancy matters. In particular the power saving in `TruncatedResidueMomentSieve.md` also holds with this weaker condition: if K≥(log N)^{a−o(1)} distinct prime tests through (log N)^a, a>1, witness fixed individual bias ε>0 on the sites of a B₃ row in [1,N], then that row has at most N^((a+1)/(6a)+o(1)) sites. The primes, unit multipliers, intervals, and pattern of site exceptions may all change with N. This provides a conditional original zero even when all tested prime projections have full support.

## Ordered products without replacement

For K real numbers x₁,…,x_K in [−1,1] put pⱼ=Σᵢ xᵢʲ and Sₘ=m! times the elementary symmetric function of degree m, with S₀=1. If p₁>0 and m≤p₁²/(8K), then Sₘ≥(p₁/2)Sₘ₋₁. For the proof use the exact Newton recurrence

    Sₘ=p₁Sₘ₋₁+Σ_{i=2}^m (−1)^(i−1) [(m−1)!/(m−i)!] pᵢ Sₘ₋ᵢ.

The preceding successive ratios are at least p₁/2 by induction, and |pᵢ|≤K. Thus the absolute error divided by Sₘ₋₁ is at most KΣ_{j≥1}(2m/p₁)ʲ. Since 2m/p₁≤p₁/(4K)≤1/4, the geometric series gives an error ≤p₁/3. This proves the claim, including m=1. Therefore if the signed average is at least ε then the average product over unordered r-subsets is at least (ε/2)ʳ, uniformly for r≤ε²K/8. Negative xᵢ are allowed.

## Fourier charging over all r-coordinate supports

Take the larger of the positive and negative exceptional sets, with size m≥|E|/2, and choose the common sign of the gⱼ accordingly. The resulting row B is still B₃. At every site of B, the preceding lemma gives an average r-coordinate product ≥(ε/2)ʳ. Thus the sum of E_B ∏_{j∈J}gⱼ across the binom(K,r) sets J is at least binom(K,r)(ε/2)ʳ.

Each product uses only characters nontrivial at all its chosen coordinates and has Fourier 6/5 norm at most 3888^(r/6), by the affine-interval coefficient bound. Different r-subsets give disjoint frequency supports even for composite pairwise coprime moduli. All these reduced rational frequencies have denominator ≤Q and are therefore Q⁻²-separated. Applying the direct trigonometric sixth-moment sieve to the m-site row and Hölder twice gives the upper bound

    binom(K,r)^(5/6) 3888^(r/6) [6(Q²+6πR)/m³]^(1/6)

on the sum of the absolute product expectations. Comparing, raising to the sixth power, and using m≥|E|/2 proves (1). The binomial factor provides powers of K even at fixed r. At full CRT scale the exponential moment in `AffineIntervalVertexConcentration.md` provides a complementary dependence on r and ε.

The same proof applies to real phase tests gⱼ(x)=cos(2πθⱼx+φⱼ). For every r-subset their signed character sums have total 6/5 Fourier norm 2^(−r/6). If all the 2ʳ binom(K,r) signed r-sums of the θⱼ are mutually δ-separated on the circle, the resulting bound is

    |E|³ binom(K,r) (ε⁶/32)ʳ ≤48(δ⁻¹+6πR).

Distinctness of signed sums is required in this last version. It can be replaced with a multiplicity loss by partitioning the frequency multiset into separated subcollections. Thus many large phase coefficients of a cubically dense row force additive clustering among their short signed sums. The log-scale Fourier and persistent empirical estimates in `MaximalFourierPhaseDimension.md` concern separate physical-scale questions.
