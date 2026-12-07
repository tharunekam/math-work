# Repeated binary blocks: every motif through period 14, and a denominator criterion at every period

Work in the high-second-word regime of [UnrestrictedThirdWordTails.md](UnrestrictedThirdWordTails.md), an ordinary W403 partial result in the narrow reduction by @kamijyojapan. In particular w is positive odd, z=2^e w, d=R−e, e≥6 and s=e−1≥R/2. Suppose

    X=2^r−1,   1≤A≤X odd,   w=A(1+2^r+⋯+2^((k−1)r)),   k≥1.

All positions within the repeated r-bit block are free, apart from the marked bit at zero. Its actual bit length is m=(k−1)r+bitlength(A)≤d; any terminal padding is permitted.

**Every such word is excluded at every height if 1≤r≤14.** For 1≤r≤32 every block is excluded if d≥2,000,000 r·2^r. More generally put B=2^(252r)−1 and

    g₀=147X²/gcd(147X²,B),     g_A=g₀/gcd(g₀,A²).

For any r, d≥max(2^26,2,000,000 r·2^r) suffices if g_A≥5, or if g_A=3 and popcount(A)/r≥1/12. In fact all but O_ε(2^((1/2+ε)r)) odd block masks per r satisfy the first criterion. For the special case A=1 this leaves only a bounded d at every r; all r≥6 have g_A≥32, and smaller periods are already closed. These are obstructions within the stated high-word regime, rather than a complete registered H2 proof.

## A 22-state carry inequality including the second word

For d sites let a and y be the first-word bit streams, with y=3a and 21a+w≡0 mod 2^d. The same local equations hold at all sites of the periodic limiting block introduced below. If t is the carry from 21a+w, then t starts at zero and lies in 0,…,21. The carry from 3a is C(t)=max(0,floor((t−1)/7)): for a nonempty prefix the odd w has positive low remainder <2^i and 3a_low/2^i=(t−w_low/2^i)/7. Equivalently this is a 44-transition direct induction. For input w_i the actual digits and next carry are

    a_i=(t+w_i) mod 2,  y_i=(3a_i+C(t)) mod 2,
    t'=(21a_i+w_i+t)/2.

In order t=0,…,21 choose the nonnegative potential
H=[0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,5,4,4,3,2,0,0].
The 44 transitions all satisfy 6(a_i−y_i)≤2+w_i+H(t')−H(t). Therefore in a full period the ordinary-minus-input density δ satisfies δ≥−1/3−θ/6, where θ is the density of w. The telescoping argument is also valid along an arbitrarily long ultimately periodic run by dividing by its length; H is bounded by 5.

The same finite identity gives a new arbitrary-shape check: writing t for popcount(w), A_i=R+s+i and B_i=A_i+R+1 for the second-word weight, summation by parts shows

    ΣS−ΣT ≥ Σ_i [(5/6)A_i+R+1]w_i − (1/3)Σ_i A_i −5R/3.

Indeed the weighted potential difference is ≤5(2R)/6. Additional third digits are nonnegative. The sum of the marked offsets is ≥t(t−1)/2. Inserting A_i=2R−d−1+i in this bound gives
R[(8t−2d)/3−5/3]+d²/6−5dt/6+5t²/12+d/2−t/4.
It increases with t for 0≤t≤d since R≥2d. At t=(19/75)d, setting R=2d in its main term gives d²·5/(12·75²)>0; its R derivative is ≥(2/225)d−5/3. Thus t≥19d/75 excludes all sufficiently large d (d≥2^26 suffices, with the bracket growing faster than the logarithmic factorial budget). In the registered regime all smaller d are already excluded. No periodicity is needed for this test.

## Denominator and complete cycles

For i<m the truncated infinite second stream is the rational −A/X, because its low kr bits are the actual k repeated blocks. Thus the input rational is q=A/(21X), its triple 3q, and the third stream is F(q)+c, 0≤c≤96. The second stream has density θ=popcount(A)/r. Write ℓ=ord_(21X)(2). Since X divides 2^(6r)−1 and 2^(6r)≡1 mod21, the factor 1+2^(6r)+…+(2^(6r))^20 supplies an additional 21, giving ℓ|126r. Both spreads σ(q),σ(3q) therefore have denominators dividing B (their periodic binary tails become geometric base-four words). Put D=den F(q). The only other denominator is from −3q²=−A²/(147X²). Clearing against B shows

    D/gcd(D,B)=147X²/gcd(147X²,BA²)=g_A.

Indeed adding any rational with denominator dividing B does not change the factor of the reduced denominator outside B, prime by prime. Since 21X|B, also D|B², g₀≤7X. For every odd prime p|X, LTE gives v_p(B)=v_p(X)+v_p(252), so g₀≥X/gcd(X,252)≥X/252.

For noninteger F, its settled states are the negative reduced representatives in [−D,−1], and the next state multiplies by 2^−1 modulo D. Every 252r shifts multiply by (1+B)^−1≡1−B mod D, since D|B². From any state (a unit modulo D) this walks the entire coset modulo D/g_A, of size g_A. The representatives in increasing order have odd common difference D/g_A; at least (g_A−1)/2 are odd. Consequently the third density ρ≥(g_A−1)/(2g_A), and its binary period divides 252r g_A. This lower bound requires no equidistribution assumption. A bounded integer carry c changes only the transient of a noninteger phase.

The ideal signed initial weight is
(2ρ+δ+θ)(R+s)+θ(R+1)+i(ρ+δ+θ).
For g_A≥3, ρ≥1/3, and the carry inequality gives both parenthesized coefficients nonnegative. The weight is at least R[1−3/(2g_A)+(9/4)θ]. Thus for g_A≥5 it is ≥7R/10; for g_A=3 with θ≥1/12 it is ≥11R/16. We may cap this initial lower bound at R. For g_A≤3 in the finite table below the exact periodic computation gives at least R directly; its check uses the full expression with lower weight coefficients even if their signs should be negative.

## Arbitrary terminal padding and numerical error

From i=m the first two streams −w/21 and −w/7 have already settled to periods dividing 6, with δ≥−1/3, by the full 147-state table in the preceding paper. Hence the middle interval [m,min(2m,d)) costs at most (2/3)R per site plus a fixed endpoint error; the full tail beyond 2m has credit at least 8R/7 per site with error ≤900R by that paper. If initial credit is aR with a≤1, then before transient costs the whole area is ≥(a−2/3)Rd/2. For 2m≤d this follows from (a−2/3)m+(8/7)(d−2m); for 2m≥d use am−(2/3)(d−m). Both are minimized at m=d/2. The positive low bits not in these intervals can be discarded.

For sharp explicit cutoffs define P=2ℓ and B'=2^P−1 instead of 252r above. The same proof gives an upper bound P G for the third period, where G=147X²/gcd(147X²,B'A²), with G a divisor of G₀=147X²/gcd(147X²,B'). If G≤3 then g_A≤3 as well. In all cases the absolute reduced numerator of F(q)+c is <2^(P+r+12): q,3q are positive <1 with one initial bit followed by a periodic negative signed state, so their archimedean spread sizes are ≤3, while D≤B'·7X. This bound is also an upper bound on the number of initial digits before periodicity starts. An arbitrary length-l subinterval of a period-P₁ word has its count within P₁/4 of l times its density: remove complete periods and bound the remaining discrepancy by P₁ρ(1−ρ) using the complementary interval. Summation by parts costs at most this count bound times the endpoint weight plus the length of the interval. Thus an all-inclusive upper bound for errors in units R is

    PG + 2ℓ + 4(P+r+12) + 2r + 2400.

Here the initial third contribution uses weight multiplier ≤4, the two first streams ≤5/2 each (periods ≤ℓ), and the initial second stream ≤4 with period r. The fixed allowance includes the finite middle and full terminal costs. With the coarser P=252r, G≤7X, this expression is <19000 r·2^r. Since 1/96−19000/2000000>1/2048, the stated uniform d cutoff gives area >Rd/2048>(d+5)log₂(d+5) in the large regime, contradicting equality.

For r≤32 the unresolved small lifts g_A≤3 are exactly enumerated without expanding all masks. For z=1, or z=3 dividing g₀, form the least positive d_z such that g₀/z divides d_z² (take the ceiling of half each prime valuation). Enumerate all odd multiples of d_z up to X, deduplicating the two lists. The 69 resulting cases all have noninteger third phase and exact initial credit >1.9R. The verifier computes all four densities with integer geometric word formulas. This and g_A≥5 cover all 2^32−1 possible odd masks across r≤32. At every r≤14 test each divisor G of G₀ with the sharper period P=2ℓ. If G≥5 use a=min(1,1−3/(2G)+9/(4r)); if G≤3 use the exact small-lift result. At d₀=99,999,998 the guaranteed residual (a−2/3)d₀/2 minus all the above errors is ≥6,643,399/3 units of R, attained at r=12. It exceeds log₂(d+5) at d₀ and thereafter grows faster than that logarithm. All smaller d have |T|≤d+3≤100,000,001 and are excluded by the [existing narrow theorem](../leading-term/hundred-million/HundredMillion.md).

Finally if g_A<5 then gcd(g₀,A)>√(g₀/5). Counting multiples gives at most τ(g₀)(1+X√(5/g₀)) exceptions. For each ε>0 the elementary bound τ(n)=O_ε(n^ε) follows by absorbing the finitely many small primes into the constant and bounding e+1≤p^(εe) at large primes. This proves the claimed small exception count. For A=1 and r=6,…,12 the explicit coarse lifts are 147,127,85,3577,341,2047,9555; for r≥13 use X/252≥32. This last conclusion is a bound on remaining d for each r, not an exhaustive finite search over all larger periods.

Source-level mathematics and exact finite arithmetic only; no official checker, signer or protected branch was invoked. Independent reviews confirmed the signed numerator bound, 2-adic denominator comparison, coset parity, and the geometric terminal partition.
