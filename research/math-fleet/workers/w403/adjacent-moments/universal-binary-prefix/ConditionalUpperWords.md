# Uniform upper projections for every fixed lower narrow word

Write M=2^R and let x be the odd R-bit word of a narrow exceptional support T in [R,2R). Let A_b(w) be the sum of the exponents b+i at the set bits of w. With the conventions of [the literal two-word calculation](SecondWordInjection.md), the first and second forced ordinary words are

    y = 3x mod M,    z = F(x)+g mod M,
    F(x) = −3x²−6σ(x)+σ(3x),    g = floor(3x/M) ∈ {0,1,2}.

Here σ spreads bit i to 2i. These are necessary for an equality W₁(S)=W₃(T), regardless of the cardinality and height of S. We use the original W403 reduction of @kamijyojapan and the earlier [sealed-prefix test](SealedNarrowPrefixes.md). Neither the claims below nor the computational checks are a proof of the unrestricted registered leaf.

## Exact conditional fibers

Fix **any** odd p modulo 2^h, 2≤h<R. Put L=R−h and allow all x=p+2^h t with 0≤t<2^L. The top L bits of y take every possible L-bit value exactly once. The top L−1 bits of z take every possible (L−1)-bit value **exactly twice**. In particular even an adversarial choice of p does not bias these respective marginals. We do not assert their independence.

Indeed y's high word is 3t+floor(3p/2^h) modulo 2^L, an invertible affine map. The exact derivative valuation from the literal two-word lemma is v₂(F(x')−F(x))=1+v₂(x'−x) whenever x≡x' mod 4 and x≠x'. It follows that (F(p+2^h t)−F(p))/2^(h+1) permutes the residues modulo 2^(L−1). Also F(x)≡0 mod4 for odd x, so adding g writes only the bottom two bits: there is no carry into the displayed high word. The high word is therefore this permutation plus a fixed translation. When L=1 the empty word occurs twice as well.

## A bound for every prefix, in the opposite direction from the sealed-prefix theorem

Fix 0<α<(√19−3)/2. For sufficiently large R, **every** odd prescribed h-bit prefix, 2≤h≤αR, has at most

    3·2^(R−h) exp(−c_α R)

upper completions that could admit any ordinary S, even when that prefix is chosen after R. The earlier projection asserted that almost every sufficiently long lower prefix blocks *all* completions; this bound applies to *every* lower prefix through the stated fraction.

By the binary hole lemma used in SealedNarrowPrefixes, applied just to p and 3p mod 2^h with base exponent R and carry-in zero, the lower first-word area deficit is at most

    D = (hR+h(h−1)/2+h+R+1)/2.

Indeed complementing the h-bit word gives a↦3a+2 mod 2^h. Carrying a pair of binary atoms cannot increase their exponent area; averaging the full-word cap and the bound from a+a·2+2 gives the displayed expression.

The free upper x and upper y areas have identical means μ₁. Dropping all lower h+1 bits of z, the free upper z has mean μ₂=(5R²−4Rh−h²−5R−h)/4. Thus μ₂−D=(5R²−6Rh−2h²)/4−7R/4−h/2−1/2. Choose δ>0 with 3δ<(5−6α−2α²)/4. Outside at most 3·2^L exp(−2δ²R/9) upper words, the three areas respectively are ≤μ₁+δR², ≥μ₁−δR², ≥μ₂−δR². This follows separately for each uniform marginal by the generating function bound for independent fair bits, product cosh(t w_i/2)≤exp(t²Σw_i²/8), with Σw_i²≤9R³. The exact fibers above justify each count; no joint randomness assumption enters.

Consequently the ordinary area exceeds the total exceptional area by at least μ₂−D−3δR², eventually larger than log₂((R+2)!). This contradicts W₁(S)≥2^(ΣS) and W₃(T)<(n+2)!2^(ΣT), n=|T|≤R. For instance α=2/3, δ=1/384 works for R≥8192: the quadratic margin is R²/36 before the three deviations, and log₂((R+2)!)≤R²/64 in this range.

## A single-word global bound

Putting h=R in the deterministic hole-area bound gives A_R(x)−A_R(y)≤(3R²+3R+2)/4. Hence every potential collision satisfies

    A_(2R)(z) ≤ (3R²+3R+2)/4 + log₂((R+2)!).

The full x↦z is injective (R≥3). The mean area of a uniform R-bit z is (5R²−R)/4; the squared weights sum to (19/3)R³+O(R²). Applying the same generating function inequality to this one coordinate shows that among all narrow lower words, at most

    2^R exp(−(3/38−o(1))R)

can collide. This estimate counts all narrow shapes with arbitrary heights on the ordinary side and no adjacency or odd-cardinality assumption on either side beyond the least-bit normalization. It is a count of possible inputs, not a claim that the remaining inputs collide.

## Exact sparse-output obstructions

If R≥5 and z=0 then x=7, by F(7)=0, floor(21/M)=0 and the two-word injection. Its three exceptional exponents lie within the earlier registered all-height narrow exclusion.

If z=2^e, 6≤e<R and 2(e−1)≥R, equality is impossible for **any** S. Its low two bits imply g=0. The two mod-8 classes and the derivative valuation against F(7)=0 imply x=7+2^(e−1)a with a positive odd integer (x≥0, 2^(e−1)>7). Since 3x<M and e−1≥5, the two binary blocks of x and those of 3x concatenate without overlap. Thus
F(x)=−42·2^(e−1)a+2^(2e−2)F(a), giving a≡−1/21 mod 2^(R−e). The upper bound 3x<M gives a<(2/3)2^(R−e), so a is the least nonnegative residue of that 2-adic integer. Its bits occur in pairs at 6i,6i+1, possibly with a single final bit, since −1/21=3/(1−64). Multiplication by 3 replaces each pair by 6i,6i+3 and each final singleton by 6i,6i+1, with no carry between blocks. Both population and area weakly increase. The fixed low blocks 7↦21 also have the same population and a larger area. Thus y alone already matches the exceptional population n and area; z supplies at least one additional mark of exponent 2R+e. Therefore W₁(S)≥(n+1)!·2^(ΣT+2R+e)>(n+2)!·2^(ΣT)>W₃(T).

The accompanying independent integer replay enumerates the actual conditional fibers, both deterministic area inequalities and every nonvacuous one-bit classification encountered through R=12. The all-R assertions use the proofs above.
