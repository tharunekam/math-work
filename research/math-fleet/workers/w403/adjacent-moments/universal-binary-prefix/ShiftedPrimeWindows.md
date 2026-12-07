# A long cluster can start anywhere in the first exceptional word

This complements [WeightedPrimeWindows.md](WeightedPrimeWindows.md) for the W403 adjacent-moment problem whose original reduction is credited to @kamijyojapan. Exponents are positive, R is the least exceptional exponent, and the ordinary set is unrestricted. Let x be the exceptional R-bit word starting at R, and y the corresponding ordinary word. Any collision forces y=3x modulo 2^R. Write W for the sum of all exceptional exponents at least 2R, and n for the full exceptional cardinality.

**Theorem.** Let R tend to infinity. Suppose that there is an integer offset g with g+ceil(R/64)≤R such that x has all its bits on [g,g+ceil(R/64)) and has b=o(R) marked bits below g. All subsequent bits are free. Let the total number s of exceptional runs through 2500R, including a unit allowance for cutting at window boundaries, stay bounded. Then no collision with T contained in [R,11R) is possible for all sufficiently large R. This includes a cluster starting within one sixty-fourth of the right end of the first word, after sublinear many exceptional bits in arbitrary positions. There is no prescribed ordinary cardinality, height or shape.

Several earlier-start conclusions are stronger:

| Maximum g/R | Excluded upper endpoint of T |
|---:|---:|
|1/64|28R|
|1/16|27R|
|1/8|24R|
|1/4|23R|
|3/8|19R|
|1/2|18R|
|5/8|17R|
|3/4|14R|
|7/8|13R|
|63/64|11R|

For each fixed run bound and any listed strict cutoff, the same conclusion permits an earlier population b≤εR for some ε>0 depending only on the run bound and cutoff: the proof below has an error at most C(s) R b+o(R²) and the area comparison has a strict margin. No uniform numerical ε is claimed.

The bound holds for arbitrary further exceptional supports within the indicated physical span, regardless of how much of the remainder of the first word is present. With no upper span restriction, the proof instead gives a necessary lower bound on remote area W. The o(R) bound on the earlier population matters: the comparison below cannot simply remove an arbitrary positive-density earlier block. The uniform fixed-run assumption can, conservatively, be replaced by (1+b+s)s^2500=o(R). All constants may be very large.

## A shifted prime-spread comparison

Retain the weighted integral Newton-polynomial expansion, denominator bounds D_h, period bounds O_h, and cyclic transition estimate from WeightedPrimeWindows. For clarity the independent second program audits the period bound for every row actually used here. Fix prime p≥5. Put q=min(1,p/64) and J=min(R,p floor(R/64)). At this prime examine the physical ordinary exponents
\[
   p(R+g),\ldots,p(R+g)+J-1.
\]
The direct term at weight p is (p−1)! times binom(p+2,2) times the p-spread of the exceptional word minus the p-spread of y. Here "direct" refers to the original equality after solving formally for its ordinary linear variable; the minus sign is inside the same factorial multiple. Only the low R-bit exceptional word is read by this direct term. In particular, p<64 is allowed: we use only J≤p floor(R/64) sites, so every source index lies in the stipulated full run.

Choose a band indexed by 1≤u≤63 with (u−1)R/64≤g≤uR/64. The same band covers the integer endpoints. The maximum required physical weight is
\[
   w=p+\lceil(pu+\min(p,64))/64\rceil-1 .
\]
Indeed the last observed physical exponent is strictly below (p+pu/64+q)R. Use only w≤2500, w<2p and p not dividing O_floor(w/2). For e an upper bound on the p-valuation of D_w put d=max(0,e−v_p(2^ord_p(2)−1)). Exactly as in the preceding paper there is an H prime to p such that p^d(2^H−1) clears all ordinary period denominators in the frozen expansion **except those due to the direct p-spreads**, and one can prescribe any nonzero residue of H modulo p. This includes every generator of form 2^{jO_h}−1 except j=p,h=1: otherwise j is prime to p, h≤w/2, and its generating order is prime to p. Orders at higher prime powers other than p can only introduce powers of their underlying prime. Extra p-adic denominator valuation is cleared by p^d.

The apparent new difficulty compared to the unshifted interval is that a monomial of weight greater than p can now contain one of those p-spreads. It cannot contain two: their total weight would be at least 2p. Nor can a p-spread be nested in a nonlinear spread: taking an arity of at least two of an ordinary word of weight at least p would again cost at least 2p. Formal elimination of the first ordinary power is essential. Thus every such monomial is linear in precisely one raw exceptional p-spread or one first-word ordinary p-spread; multiply by its other factors expanded as their ordinary bounded rational endpoint atoms. Raw powers of the exceptional integer have endpoint forms with nonnegative exponents as well. Each resulting product gives one shifted p-spread with a coefficient whose denominator can already be cleared. Its overall physical displacement beyond pR is at least R: the additional positive formal weight supplies a factor M=2^R, and every endpoint anchor is nonnegative. The cost of all coefficient atoms in this monomial is O_p(s^{w−p}).

At relative observation position pg+j, 0≤j<J≤R, a displacement Δ≥R means a source index floor((pg+j−Δ)/p)<g; a negative source index contributes nothing. For each run [a,b) of its source, the spread is (2^{pb}−2^{pa})/(2^p−1). Completed runs have integral value even at a partial cutoff. For an active run the partial numerator has residue −1 modulo 2^p−1; identities involving an integer shift are interpreted up to a common power of 2. Therefore the shifted term causes no new denominator at all except when that earlier source bit is 1. At most p times the earlier population sites are bad for each coefficient atom. The first-word carry for y=3x changes O(s) bits: on every constant run the addition of x and 2x stabilizes after at most two bits. In particular the earlier population of y is ≤b+O(s). All the higher-weight p-spread terms combined therefore corrupt at most O_p((b+s)s^{w−p}) observation sites. This count discards sites, rather than changing their multiplicities or attempting to bound sizes of the completed integer endpoint sums.

Off those sites the only uncleared denominator is the one direct p-spread. For the mandatory full block x=y=1 except for O(s) source bits, its class is, up to sign and a dyadic rotation,
\[
  c_p/(2^p-1),\qquad c_p=(p-1)!\,p(p+3)/2.
\]
Apply the same cyclic multiplier and signed-digit population lemma as in the prior paper. With the exact listed rotation h, let r be the cyclic number of 0-to-1 transitions in (2^h−1)p^d c_p modulo 2^p−1 and k be the exhibited signed binary weight of p^d. A settled phase with that class has population density at least ρ=r/(2pk). At any fixed weight the rational partial phase is constant up to a binary shift between successive endpoints; period and absolute coefficient bound are finite constants depending only on the weight. Cut the intervals at all endpoint anchors of the complete expansion. On each resulting constant-phase interval the cleared class and the active/finished status used above cannot change except by a dyadic shift. The combined endpoint and digit-transient loss is O_p(s^w), by the established weighted endpoint bound. Discarding all bad intervals costs the preceding bound on their *total length*. Hence the density estimate holds in the remaining intervals, with the same two errors. A period may be enormous; it is still fixed independently of R. The same estimates are valid on every suffix of the observation range, which justifies the linear physical-weight integration.

## From disjoint words to an area exclusion

The tested p-intervals are disjoint for different primes: their starts differ by at least R+g and their lengths are at most R. Up to O_p(R(s^w+(b+s)s^{w−p})), each contributes at least
\[
 \rho_p \left[p(1+g/R)q+q^2/2\right]R^2
\]
to the sum of ordinary exponents. Integer cutoffs cost only O_p(R). The first ordinary word and the first exceptional word themselves have physical areas differing by O(Rs). The elementary estimates W_1(S)≥2^{ΣS} and W_3(T)<(n+2)!2^{ΣT} now bound the remote exceptional area below by the sum of these contributions minus the cumulative errors and log₂((n+2)!). More generally a fully occupied interval is unnecessary in the formula itself: count only matched occupied source locations in [g,g+J/p). Their weighted ordinary-area lower bound is p²ρ_p times the sum of the corresponding physical exceptional exponents, up to the same losses.

For a fixed-ratio span n=O(R), so the factorial loss is o(R²). The physical maximum remote area through βR is (β²−4)R²/2+O(R). Using the lower endpoint g/R=(u−1)/64 for each band proves the table by strict rational comparisons. There are 1,336 selected prime-and-band rows, 39 different primes and 60 different rotation certificates. In the worst band u=63 the six retained primes are 5,11,59,107,347,719. Their rational area lower bound is

    76995444317291 / 1312149553152 > 117/2,

the strict margin needed for the complete 11R claim.

The main verifier finds eligible orders, rotations and sums independently of prelisted rows. The second verifier takes the output rows, uses a direct dense valuation recurrence rather than the optimized knapsack, checks each chosen rotation and fraction independently, and verifies the completed-versus-open endpoint and population rules on 282,096 literal spread sites and 165,600 displaced-population fixtures. Neither program is a stock checker or evidence of signed intake. No complete unrestricted H1/H2 proof is claimed.
