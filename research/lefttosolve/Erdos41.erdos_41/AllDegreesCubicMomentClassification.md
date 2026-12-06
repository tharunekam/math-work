# Exact quadratic-moment digit optimum for every finite extension degree

Let e≥1 be fixed and p tend to infinity through primes. In the affine B₃ moment graft of [MomentJetSubspaceBarrier.md](MomentJetSubspaceBarrier.md), the optimal lower logarithmic exponent in a row with positive critical upper density is as follows.

* If e has a prime divisor congruent to 2 modulo 3, let m be the smallest such prime. The exponent is m/(6m−1), except when e=m is an odd prime, in which case it is 1/6.
* If e has no such prime divisor, the exponent is e/(6e+gcd(e,3)).

Each stated exponent is attained with a uniform power lower bound at all sufficiently large heights. The exact global maximum is 2/11, attained at every even degree. The exact odd-degree maximum is 5/29, attained at every odd multiple of five other than five itself. Higher degrees and arbitrary affine mixing of the two high moment coordinates do not improve these limits. The theorem uses low radix and old endpoint comparable to p^e and full new endpoint comparable to p^{3e}, with ordinary radix b comparable to p. It makes no claim for other constructions of B₃ sets.

## Arithmetic upper bound from the tangent spaces

Write a=e/3, r=floor(a), and s=r+1. The field-product estimate says that the minimum possible dimension lower bound for T² when dim T=s is

    k(s)=min_{v|e} (e/v)(2 ceil(s v/e)−1)
        =min_{v|e} (e/v)(2 floor(v/3)+1).

For the second equality, s is the least integer greater than e/3, so ceil(s/(e/v)) equals the least integer greater than v/3; this remains true when e/3 is not an integer because e/v is an integer. More explicitly, (e/v) floor(v/3)≤e/3<s≤(e/v)(floor(v/3)+1). The jet and interval bound in [MomentPrimePowerOptima.md](MomentPrimePowerOptima.md) gives an upper exponent a/(e+k(s)+a) for all e, without a prime-power restriction.

The ratio (2 floor(v/3)+1)/v is 2/3−1/(3v) for v≡2, 2/3+1/(3v) for v≡1, and 2/3+1/v for v≡0 modulo 3. If a divisor v≡2 exists, its smallest possible value is exactly the smallest prime factor m≡2: to have residue 2 a product needs such a prime factor. The minimum is therefore attained at m and gives the claimed m/(6m−1) upper bound. If no such prime divides e, every divisor is 0 or 1 modulo 3. If 3∤e, the best is v=e. If 3|e, every divisor v≡1 is at most e/3, so its positive correction 1/(3v) is at least 1/e; v=e again suffices. The two resulting bounds are e/(6e+1) and e/(6e+3).

## Polynomial flags when the additive correction is positive

Choose a polynomial generator η for K/F_p and the nested subspaces T_s spanned by 1,η,…,η^{s−1}. Their square spans have dimension min(e,2s−1). Use the successive digit allocation from MomentPrimePowerOptima.md, which needs only a supplied nested flag for its lower-bound argument. Its attained exponent is the minimum over r=0,…,e−1 of

    max(a,r)/(e+min(e,2r+1)+max(a,r)).

For r≤a it is nonincreasing in r. For r≥a it is nondecreasing: before saturation the expression is r/(e+3r+1), and afterwards it is r/(2e+r), both increasing. Therefore only floor(a) and ceil(a) need comparison (omit an index outside the range). When e is divisible by 3 the minimum is e/(6e+3). When e≡1 the minimum is e/(6e+1). When e≡2 and e≥5 it is 1/6. These evaluations follow by substituting e=3u,3u+1,3u+2 in the two displayed ratios; the small values e=1,2,3 are evaluated directly. This proves sharpness in the no-prime-divisor case. For e=m an odd prime ≡2, the full Kneser function at **every** s is min(e,2s−1), since there are only two divisors. The jet upper therefore matches this polynomial lower at 1/6, proving the odd-prime exception.

## An index-m subfield and a partially filled next coefficient

Now assume m≡2 and let d=e/m≥2, K viewed as a degree-m extension of its subfield H=F_{p^d}. The case m=2 is already achieved by the quadratic-subfield grouping in [MomentFieldDegreesThroughSix.md](MomentFieldDegreesThroughSix.md), including e=2. Take m≥5 and put k=(m+1)/3. Start with the entire H-polynomial slice spanned over H by 1,η,…,η^{k−1}. Its parameter dimension is kd and its square span has exactly (2k−1)d prime-field dimensions, since 2k−2<m. Put those square digits below its kd parameter digits. The old count p^a persists while the first slice grows at least linearly in X/p^{e+(2k−1)d}. At the crossover p^{e+(2k−1)d+a} the resulting lower exponent is exactly m/(6m−1). The slice has room beyond this crossover since a=(k−1/3)d<kd. Its p^{kd} points are reached by height O(p^{e+(2k−1)d+kd}).

After this base slice, fill additional H coefficients one prime-field coordinate at a time. Choose a polynomial prime-field basis inside H. If k′≥k entire H coefficients have been installed and the next coefficient uses its first r prime-field basis vectors, 1≤r≤d, the square span has dimension at most

    D ≤ min(e,2k′d+min(d,2r−1)) ≤ 2k′d+2r−1.

Indeed the squares of the partial H-coefficient span at most 2r−1 positions in its polynomial basis (or all d), and the preceding coefficient positions contribute at most 2k′ blocks of d. Reduction by the defining polynomial of η cannot enlarge the total span. The square spaces form a nested chain, so choose a coordinate basis adapted to these actual spaces, adding newly needed square digits before each new linear digit. The old fully installed parameter slice has dimension t=k′d+r−1. The worst ratio across this next level is at least

    t/(e+D+t) ≥ m/(6m−1).

For the inequality it suffices that (5m−1)t ≥ m(e+D). With the displayed upper bound for D the difference is at least

    ((3m−1)k′−m²)d + (3m−1)r − (4m−1).

It increases with k′ and r. At k′=k, r=1 this reduces to ((2m−1)/3)d−m ≥0 since d≥2 and m≥5. This covers all further layers up to the full field. The layer-count proof from MomentPrimePowerOptima.md now gives the uniform power lower bound, the critical upper peak and the matching lower logarithmic exponent.

The accompanying integer regression evaluates the full jet upper optimization for e=1,…,800 and compares by cross multiplication to the closed formula; it also checks the worst inequality of the index-m construction for each admissible pair of dimensions.
