# The second ordinary word reconstructs the exceptional word

**Exact theorem.** Fix R≥3, M=2^R, and any finite positive-exponent tail B⊂[2R,∞). Let T be B together with any subset of [R,2R−1] that contains R. The bits of the forced ordinary mask at positions [2R,3R−1] uniquely determine the exceptional mask at [R,2R−1]. Knowing the lower ordinary bits is unnecessary. This holds for arbitrary tail height and either cardinality parity.

This concerns the actual equality W₁(S)=W₃(T) in the adjacent-support OEIS A359795 reduction; the predecessor is credited to @kamijyojapan. The proof gives a linear number of bit-lifting steps to reconstruct the exceptional mask or decide that an alleged second word has no preimage. It also bounds the number of possible equality supports in the **entire narrow window**, with no structural or cardinality condition on the ordinary support. This is not an unrestricted no-collision proof or a signed checker verdict.

## Exact two-word expansion

For nonnegative integer x, put σ(x)=Σ_(i in its bit set)2^(2i), and use least nonnegative residues modulo M. Write x=Σ_(e∈T∩[R,2R))2^(e−R); x is odd and 1≤x<M. Let b=Σ_(e∈B∩[2R,3R))2^(e−2R). The ordinary prefix is uniquely forced because adding bit e changes W₁ by 2^e times the odd W₂ of all lower marks. Its first two normalized words y,z obey

    y = 3x mod M,
    z = floor(3x/M) − 3x² − 6σ(x) + σ(3x) + 3b   (mod M).      (1)

In fact W₃≡1+3Mx+3M²b+12M²e₂(x) modulo M³, while W₁≡1+My+M²z+2M²e₂(y). Here e₂ is applied to the individual set-bit powers of its mask. Substitute 2e₂(u)=u²−σ(u), y²≡9x², and σ(y)≡σ(3x) mod M, giving (1). Remote bits above the measured words do not contribute.

Write F(x)=−3x²−6σ(x)+σ(3x). If x,x' are distinct odd integers in one class modulo 4, let j=v₂(x'−x)≥2. Then

    v₂(F(x')−F(x))=j+1.                                       (2)

Indeed v₂(x'+x)=1. The quadratic difference therefore has valuation j+1. The two spread-bit differences are divisible by 2^(2j), since each pair of arguments agrees in its first j bits. As 2j>j+1 there is no cancellation. Modulo 8 the two classes separate:
F=4 for x≡1 mod4; F=0 for x≡3 mod4. This follows by evaluating the first two spread bits and using x²≡1 mod8.

Consequently (z−3b) mod8 specifies both the class and k=floor(3x/M): the possible residues are 4,5,6 for the first class and 0,1,2 for the second. Equal output words force equal classes and equal k. By (2), distinct candidates would have to differ by a multiple of M/2. But they lie in the same interval [kM/3,(k+1)M/3), of length M/3. This proves injectivity.

The inverse starts with this class modulo 4 and k. For j=2 through R−2, try the jth input bit so that F(x) agrees with z−3b−k modulo 2^(j+2). By (2) exactly one of the two choices gives this next bit. Of the two remaining representatives modulo M/2, test their carry k and full equation (1). At most one survives. The two prohibited low output residues or a failed final test give no preimage.

## Uniform density for the genuine narrow problem

Let p(x) be population. For B empty and R≥8192, at most

    3 Σ_(i≤⌊5R/12⌋) binom(R,i)

odd low masks x could occur in any equality, with S completely unrestricted. Indeed if p(x)≤7R/12 and p(y),p(z)≥5R/12, the first two ordinary words alone have area (sum of physical exponents) ≥(R+2R)5R/12. The exceptional area is at most 2R·7R/12. The surplus is at least R²/12. For n≤R the strict upper W₃(T)<(n+2)!2^(ΣT) and log₂((n+2)!)≤R²/64 at this R then give a contradiction. A possible collision must have an atypical x, y or z. The input word itself and both output maps are injective. Counting the three binomial tails, with symmetry for the upper input tail, gives the displayed bound. The count is over actual odd masks; using the full unrestricted binary cube for each upper estimate is conservative.

Here and below the upper bound on W₃ follows by dividing by its top term (n+2)!2^(ΣT)/2. Each complementary jth elementary sum of reciprocal weights has falling denominator at least 3^j, and their total reciprocal weight is <1. Hence the normalized factor is ≤exp(1/3)<2.

The stronger weighted conclusion is uniform over fixed remote tails. For any fixed β<5/4 with β≥0, any finite B⊂[2R,∞) of total exponent sum ≤βR², and all sufficiently large R, the number of potential colliding low masks is at most

    3 · 2^R exp(−2δ²R/9),  whenever 0<3δ<5/4−β.               (3)

The lower limit on R depends only on β,δ, not on the positions or population of B. Explicitly it suffices that

    (5/4−β−3δ)R²−R/4 ≥ ((1+β/2)R+2) log₂((1+β/2)R+2).

The average area μ₁ of an unrestricted length-R bit word placed at R is (3R²−R)/4. At 2R its average μ₂=(5R²−R)/4. Exclude the three events
A₁(x)>μ₁+δR², A₁(y)<μ₁−δR², A₂(z)<μ₂−δR². On the complement, even after paying the full tail area, the forced ordinary area exceeds the total exceptional area by at least the left side above. Since |B|≤βR/2, the right side pays the factorial for every candidate. The full ordinary height never enters.

For the count, the elementary product bound for a uniformly random unconstrained binary word is
E exp(t(A−μ))=∏ cosh(tw_i/2)≤exp(t²Σw_i²/8)
for nonnegative physical weights w_i. Optimization gives either one-sided tail at distance δR² probability ≤exp(−2δ²R⁴/Σw_i²)≤exp(−2δ²R/9) since w_i<3R. Each event therefore has at most the corresponding number of raw words. Apply the two separate injectivity statements to pull the output events back to low inputs, then take their union. No joint independence of x,y,z is assumed.

For example, among all subsets of [R,⌊λR⌋] containing R with 2≤λ<3 fixed, the possible equality fraction is exponentially small in R. The second portion beyond 2R has mean area ((λ²−4)/4)R²+O_λ(R), strictly below (5/4)R². Choose a fixed β between these constants. The same product bound makes exceeding βR² exponentially unlikely; condition on each other high tail and apply (3). Dividing by the count of odd low words costs only a factor two. The endpoint λ=3 is not asserted.

## Odd starting-order comparison

There is a related bounded-multiplicity lemma for W_a(S)=W_d(T) with distinct fixed positive odd a,d. Let h=v₂(a−d) and compare ordinary words y,z to a fixed exceptional tail. Then each z has at most (a+d−1)·4^h odd preimages, uniformly in R. This last generalization is a mathematical corollary; the sharp one-to-one result for a=1 extends to a separate family below.

Indeed ay≡dx mod M and k=(dx−ay)/M has at most a+d−1 integer possibilities. The next word obeys
a z≡k+d b+d(d+1)(x²−σ(x))/2−a(a+1)(y²−σ(y))/2.
After multiplying by a² and using a²y²≡d²x², the quadratic coefficient is ad(a−d)/2. Fix k and an odd residue class of x modulo 2^(h+1). For two inputs differing at valuation j≥h+1, the quadratic difference has valuation j+h, whereas both spread differences are divisible by 2^(2j); multiplication by the odd ratio d/a preserves the initial j equal bits of the two y words. Thus equal z forces j≥R−h, leaving at most 2^h witnesses on each of the 2^h odd classes. If R≤h+1 the raw population bound already suffices.

The standalone checker completed 49,140 forward comparisons across three fixed tails, 98,280 constructive inverse decisions (49,140 nonimages), 3,060 direct literal moment comparisons with a further remote mark block, and 16,256 pairwise valuation tests. The modular identities and carry disjointness prove the result for every R; these finite tests independently exercise the implementation.


### Sharp lifts for W₁ against any odd W_d

Write d=1+kq>1, q=2^h and k odd. For R≥2h+1 each second word has at most (k+1)/2 odd preimages. In particular **every d=2^h+1 gives an injective second word**, not only d=3.

The correction besides the carry and fixed tail is
F_d(x)=−d(d−1)x²/2−d(d+1)σ(x)/2+σ(dx).
For odd x, dx≡x+q mod 2q, so σ(dx)−σ(x)≡q² mod 2q²: only the hth bit toggles, and its sign is immaterial at this modulus. Since x²+σ(x)≡2 mod4,

    F_d(x) ≡ −2kq P(x)   (mod 2q²),      P(x)=(x²+3σ(x))/4.

To see the cancellation explicitly, the remainder before reduction is −k²q²(x²+σ(x))/2 plus σ(dx)−σ(x). Also P is an integer, since odd x²≡σ(x)≡1 mod4. On all odd arguments it satisfies v₂(P(x')−P(x))=v₂(x'−x)−1. For j=v₂(x'−x)=1 the spread difference has exact valuation 2 and the two odd squares are equal mod8. For j≥2 the quadratic difference has exact valuation j+1 while the spread difference is divisible by 2^(2j). Dividing by 4 gives the claim. Hence the q odd residue classes modulo 2q are encoded bijectively by F_d modulo 2q² into the q multiples of 2q.

Now z−d b equals the carry ℓ=floor(dx/M) plus F_d(x) mod M. The carry is fixed modulo 2q, allowing at most (k+1)/2 options in [0,kq]. Each exact carry recovers x mod2q by the encoding. Within this class the valuation of a difference of F_d is j+h for j≥h+1 as in the preceding lemma. Equal z therefore fixes x modulo M/q. A carry interval has width M/d<M/q, giving at most one witness per carry. The verifier additionally checks 8,128 isometry pairs and 59,936 inputs for 108 order/width pairs, including 31 injective power-plus-one widths.
