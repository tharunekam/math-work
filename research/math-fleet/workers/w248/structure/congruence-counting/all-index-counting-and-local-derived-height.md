# Exact counting degree and exact derived-set height at every bounded marked systolic defect

Let λ=(3+√13)/2, α=λ^(1/4), a=log α, d=−2 log((1+5/√13)/α³)/a=0.1750278158… . At level n≥32 put D(n)=s(n)−J(n), with s(n) the true principal marked systole for either original marking and J(n)=2 arcosh(n/2)/a. Let E be the set of finite limits of D(n) along n→∞. Write T=log X/log λ and m(C)=max(1,⌊C/d⌋).

**For every real C≥0, without an upper cutoff,**
    
    #{32≤n≤X : D(n)≤C} ≍_C (1+T)^m(C).

The compact set E∩[0,C] has **exact Cantor–Bendixson height m(C)**: its m(C)-th ordinary derived set is empty and its preceding derivative is nonempty. In particular md actually belongs to the (m−1)-st derivative of E∩[0,md] for every m≥2. The global spectrum has height ω, and each bounded part now has its exact height.

For every integer m≥3 and md<C≤md+0.02 the exact leading count is T^m/(2m·m!)+O_C(T^(m−1)). At C=md the leading coefficient halves. All but O_C(T^(m−1)) counted levels have first changed signed sphere g_n(L)=g_∞(L)−4L at L=s(n)/2 with only pair identifications. Their aggregate signed first-sphere loss over *all* counted levels is 8T^(m+1)/(m+1)!+O_C(T^m), also halved at C=md. The projective aggregate has half these signed coefficients. For every m≥2 and md≤C≤md+0.02 the highest surviving derived set is the singleton {md}.

The earlier index-one-counting-staircase.md proves the starting interval C<log(2)/a and establishes the positive coding, the shortest-path rigidity and the generic trace separation used here. The following two-cut argument handles arbitrarily large congruence index and proves the statements globally.

## Split inside two long regular gaps and use the less expensive half

Fix C. All sufficiently large levels with D(n)≤C have hyperbolic shortest word. Take a positive cyclic representative of its conjugacy class with the alternating marked spelling realizing exactly its shortest length ℓ. In positive shear notation the cyclic digits are the run lengths and are measured with cost k+1. Outside a bounded number (depending on C) of exceptional digits k≠3, the pattern consists of threes. The total cost of the exceptional digits is bounded in terms of C. This follows from the cyclic operator norm loss as in odd-girth-and-quadratic-norm-index.md. Both the primitive sign and the full trace index below are invariant under choosing this representative.

On the circle of marked letters put h=⌊ℓ/2⌋. There are cuts i such that both i and i+h lie at distances tending to infinity from all exceptional letters, uniformly as ℓ→∞ at fixed C. Indeed the exceptional positions and their translates by −h occupy O_C(1) letters with O_C(1) complementary intervals. The longest such interval has length ≫_C ℓ, so take its middle. Adjust each of the two cuts independently by at most eight letters to a positive R³H³-period boundary, where R and H now denote the two positive unit shears. This preserves diverging distances to all anomalies and makes each arc an even number of digit runs. If the word is entirely periodic use arbitrary such boundaries. Let P,Q be the determinant-one positive matrices of the two arcs. Then W=PQ, h_P+h_Q=ℓ with |h_P−h_Q|≤34, and each arc has arbitrarily long pure ends of M=C₃². If an entire arc is pure these ends just designate portions of that one long string.

Let W≡εI mod n and define B₀=(Q−εP⁻¹)/n. This is a nonzero-determinant integral matrix satisfying

    k=det B₀,      n=−ε tr(PB₀)/k,       Q=−ε B₀ P B₀/k.

Its entries are bounded in terms of C since h_P,h_Q=ℓ/2+O(1) and α^(ℓ/2)≪_C n. In particular only finitely many B₀ occur. By moving both cuts simultaneously by a complete period in either direction for a number of periods tending to infinity, the matrices at the shifted cuts are exactly M^(−j) B₀ M^j and obey the same bound. Thus for sufficiently large n we have B₀M=MB₀: if the commutator is nonzero, at least one off-diagonal eigenprojection is nonzero and grows exponentially in one direction. Equivalently, since the bounded integer box is finite, two shifted matrices are equal and commutation with a positive power of M forces commutation with M, which has distinct positive eigenvalues. Hence B₀ commutes with B=C₃ as well. The same applies with P,Q interchanged. The absolute index K=|k| satisfies |tr W|=|2−n²k| and is the same after that interchange.

For counting it suffices to retain either half, its bounded integral half-cut matrix, and the bounded length difference. If P contains exceptional digits, merge its initial and final B-gaps into one cyclic gap inside tr(PB₀), which is allowed by commutation. The total merged gap and the other gaps completely determine n. They also determine the entire conjugacy class of W up to bounded choices. Indeed redistributing the two endpoint portions by a power of B conjugates P by that power. It conjugates Q by the identical matrix via Q=−ε B₀ P B₀/k. Even powers are conjugations in SL₂(Z), and an odd power gives at most the two possible parity classes in GL₂(Z) relative to SL₂(Z). Thus this merging never costs an extra unbounded parameter, even when counting cyclic shortest conjugacy classes with multiplicity. If P is pure, it has only one nonnegative parameter and determines the class by the same identity.

## How many of the cheaper half's gaps can grow?

Take a subsequence of levels with fixed C,K, fixed exceptional digit patterns in each arc, and limiting gap exponents (each fixed or tending to infinity). In a half containing anomalies its cyclically merged boundary gap goes to infinity and its two original portions each go to infinity. Its diverging gaps separate the exceptional digits into nonempty finite groups. Let r_P be the number of these groups, and let Δ_P be the sum of their individual costs

    −2 log(bᵀG b/α^(cost G))/a,

with b a positive unit Perron vector of B and G the finite exceptional-digit group including intervening ordinary threes. If P is pure assign r_P=0, Δ_P=0. Define r_Q and Δ_Q analogously. In the full cyclic product all group contributions multiply. This is because B^j/λ^j tends to bbᵀ in each diverging gap, including those on both sides of the two cuts; no finite group crosses a cut. The fact that the two integrally merged half gaps differ from the full cyclic gaps is immaterial: all these normalised long powers have the identical Perron projection. Therefore

    lim D(n) = log(K)/a + (Δ_P+Δ_Q)/2.

In detail, |tr W|/α^ℓ tends to the product of the projected normalized group factors. Also |tr W|/n²→K and exp(2 arcosh(n/2))/n²→1. This proves the identity, including the case of a pure arc.

Every group costs at least d. A single short digit 2 costs exactly d, whereas every other group costs strictly more than d+0.02 by the norm bounds in the index-one staircase proof. Suppose C<log(K)/a+rd for an integer r≥1. It is impossible for both halves to have at least r growing groups. Uniformly, in at least one nonpure half its r-th largest merged gap is bounded by a constant depending on C,K, or there is a pure half. Otherwise one could take a sequence where both r-th largest gaps tend to infinity and obtain the preceding contradiction. Padding with zeros when a half has fewer than r gaps makes the statement literal. This compactness argument yields a finite set of choices for all but r−1 gaps in the selected half. All gaps are ≤O_C(1+T) for n≤X.

In particular if K is fixed with log(K)/a≤C, the number of such levels, and even the number of positive shortest cyclic conjugacy classes at them having that index, are each

    O_C((1+T)^max(1,⌊(C−log(K)/a)/d⌋)).

If log(K)/a>C only bounded n occur. The index ranges over finitely many integers depending on C. This proves the upper counting degree claimed for every C. It also bounds *all* nonunit-index cyclic patterns at a near-threshold tolerance: at C≤md+0.02 every K≥2 contributes O_C((1+T)^(m−1)) for m≥2. In fact the quadratic-norm obstruction additionally precludes K=2 entirely at large n. The nonunit bound is separate from square-root decoding and uses the exact determination of Q from P and B₀.

## Matching growth, exact coefficients, and shortest signed fibers

For K=1 we may use the positive integer square-root argument at every C. The sign of the trace and the principal sign select (W±I)/n as an integral positive square root of determinant ±1. Its cyclic marked half digit sequence repeats with the appropriate shear interchange. Near md only m isolated 2s can supply m freely growing gaps: another group in a decomposition into m groups costs at least d+0.02, with strict margin. All other positive index-one parameter choices have count O_C(T^(m−1)). This is the same group argument now applied to the square root itself. The distinct candidate traces of ∏ A B^(g_i) with m isolated 2s are given by the generic dihedral rigidity theorem for every fixed m. The proof there by comparing the full-dimensional Newton cubes never used an upper bound on m.

For C≥md and m≥2 these candidates yield ≫_C T^m actual levels in the window. Above md use all sufficiently large gaps. At md use a large even, unique smallest gap separated from the next by a fixed large constant, which gives a strict candidate defect below md. Distinct totals yield disjoint trace ranges once the minimum gap is large. A candidate relation, even if shortened at its level, puts its level inside the claimed upper window. Together with the equality family for m=1 this proves the degree for all C.

For a leading coefficient when md≤C≤md+0.02, the only remaining issue is whether a candidate relation at or near md might not be shortest. All sufficiently large bounded-defect shortest lengths are even by the odd-girth theorem. Thus a shortening saves at least two letters. All candidates with large minimum gap have 2L−J(n) within, say, 0.1 of md. If shortened, their levels are in the window C′=md−1.9; if C′<0 none occur. The already proved general upper bound at C′ shows that these levels contribute O_C(T^(m−1)). The count of raw nongeneric gap vectors is likewise O_m(T^(m−1)), without any assumption about their fiber multiplicities. For the remaining triples or higher tuples the dihedral division and the even-smallest-gap half count apply exactly as in the index-one staircase. This proves both leading coefficients.

The earlier shortest-hexagon-path argument excludes alternative minimal cycles for the generic 2,3 digits. Different nonunit or exceptional positive patterns together supply only O_C(T^(m−1)) cyclic classes by the two-cut and square-root bounds. The number of singleton-digit alternative paths per period of any of these classes is uniformly bounded at fixed C. Thus the same cut decoding gives exactly 4L first signed losses and only pair fibers away from the O_C(T^(m−1)) exceptional levels. All exceptional spelling contributions to the aggregate are O_C(T^m) because each class supplies only O_C(T) cuts. This gives the fourth and higher order aggregate formulas without assuming every shortest relation has index one.

## Exact local topological height

For a closed bounded portion of the limit set, allow a slightly larger tolerance C+η chosen so ⌊(C+η)/d⌋=⌊C/d⌋. Keep the cheaper half and the finite data as above, now ignoring the extra savings available at K>1. There are at most m(C) free merged gap parameters. In the pure case allow one. With h the selected half cost and e=ℓ−2h bounded and fixed along a subsequence, n=|tr(PB₀)|/K. The normalized trace |tr(PB₀)|/α^h is a continuous absolute-value polynomial in the remaining variables (−λ⁻²)^g after absorbing the fixed gaps, the common factor λ^Σg and the fixed digit costs. It stays bounded away from zero on the actual sequence by n≍_C α^h. Therefore the limiting defect is a continuous function of the gap variables on a compact subset, using

    α^D → α^e / (lim n/α^h)².

At least one free gap tends to infinity, hence one coordinate on this compactified parameter space is zero. The p-fold product of {t^j:j≥0}∪{0}, restricted to a face union with at least one zero coordinate, has empty p-th derivative. This follows by counting the zero coordinates after each passage to a derivative. Continuous images of compact metric spaces cannot increase this finite height. Finite unions do not increase the maximum either. It follows that (E∩[0,C])^(m(C)) is empty.

Conversely the m-isolated short digits have a limiting normalized trace polynomial in the even gap variables, with all partial derivatives at the origin nonzero and strictly positive. In a small nonnegative cube the limiting *candidate* defects therefore lie at or below md, with strict monotonicity in every coordinate. The induction in systolic-defect-derived-ranks.md, allowing for a fixed integer shortening b on each subsequence, gives md−b in (E∩[0,md])^(m−1) for some b≥0. If b≥1, a small neighborhood of md−b lies strictly below (m−1)d, so the just proved upper bound makes this impossible. Thus b=0. This proves exact height for every interval and the claim on md itself. At very small C the equality sequence already puts zero in E.

Finally for m≥2 and md≤C≤md+0.02, the nonunit indices and the nonleading index-one templates have at most m−1 free gaps. By taking η sufficiently small we preserve the strict nonleading group cost exclusion even at the upper endpoint. Their parameter images cannot contribute at the (m−1)-st derivative. On the remaining m-single-2 templates a point in that derivative must have all m parameters zero in the compactification, and then the defect is exactly md. The lower argument realizes that point, so the top derivative is precisely {md}.

## An explicit nonunit transport near the actual signed first rank

Take M=B², H₀=I+B=[[4,1],[1,1]], R=[[1,1],[0,1]] and Z=[[7,3],[2,1]]. Here det H₀=3 and H₀R H₀=3Z. For s=u+v take P=M^u R M^v and Q=M^u Z M^v. Then Q+P⁻¹=n H₀ and PQ≡−I at n=tr(PH₀)/3=2(M^s)₁₁. The full trace is 3n²−2. Moving u while keeping s fixed conjugates the entire W by a power of M, directly illustrating why the two end lengths must merge in counting nonunit conjugacy classes. The first levels are 2,20,218,2378,25940. The attached replay checks 703 such integral cuts.

For s≥1 the index-three spelling has cyclic cost 16s+8: write Z=R³H² with H the lower shear and merge the adjacent R-runs. The same n is tr(M^s R³), whose square supplies an index-one relation at length 16s+6. This shorter word is in fact systolic for large s. We have n/α^(8s)→2λ²/(1+λ²)>α², the final inequality being equivalent after squaring to 4λ>13 by (1+λ²)²=13λ². Thus J(n)>16s+4 eventually, and all principal words at this even level have even length. So the explicit nonunit relation lies exactly two letters above the true shortest length. At n=218 independent projective BFS gives the first loss at 19, with 171 fewer points at that sphere. No claim of index three at the shortest length is needed in the general proof.
