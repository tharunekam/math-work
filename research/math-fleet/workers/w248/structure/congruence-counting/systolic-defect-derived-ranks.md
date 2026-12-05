# The full systolic defect spectrum has Cantor–Bendixson height ω, and eleven independent gaps govern actual first signed ranks

Write s(n) for the marked principal systole, J(n)=2 arcosh(n/2)/log α, λ=(3+√13)/2, α=λ^(1/4), and a=log α. The signed and projective systoles agree for n>2. Define E to be the set of all finite limits of s(n)−J(n) along sequences n→∞. Its derived set E′ consists of the limits of sequences of pairwise distinct points of E. Iterate this ordinary real derived-set operation a finite number of times.

1. For every C≥0, the portion of E in [0,C] is countable, compact, and has finite derived-set rank. For example its (2+⌊21(C+1)⌋)-th derivative is empty. Every d in E satisfies **α^d∈Q(√13,α)**. E is locally nowhere dense and has Lebesgue measure zero.
2. Let B=C₃, A=C₂ for C_k=[[k,1],[1,0]], let b be a unit Perron vector of B, x=bᵀAb, and put d₁₁=−22 log(x/α³)/a=1.9253059733… . The **tenth derivative of E∩[0,1.926] contains d₁₁**. In particular, ten successive passages to accumulation points still leave a point in this small interval.
3. The full E has **nonempty unbounded derivatives of every finite order and empty ω-th derivative**. Its one-point compactification has ω-th derivative exactly {+∞} and (ω+1)-st derivative empty. Each of its finite derived sets contains an unbounded sequence whose fractional parts are equidistributed mod one. The logarithmic counting exponent for bounded defects grows at least and at most linearly in the tolerance.
4. For every 0<γ<2/11, at least c_γ(log X)^11 different levels n≤X satisfy |s(n)−J(n)−d₁₁|≤n^(−γ) for all sufficiently large X. In this construction the first changed original signed sphere is at L=s(n)/2, all preceding integral balls inject, and **at least 4L signed points are lost at that very first rank**. The bounds concern exact finite quotients. The universal adjacent-rank question remains open.

## Odd principal words and a two-letter integrality gain

The reductions of the marked matrices S,T,T⁻¹ modulo two all act as transpositions on the three nonzero vectors of F₂². Thus permutation sign is exactly marked word-length parity, including for signed markings. An odd-length principal relation forces n odd, since otherwise its reduction modulo two is the identity. For a hyperbolic relation choose the representative W≡I mod n, put tr W=2+k n² with nonzero integer k, and reduce its trace modulo two. A transposition in GL₂(F₂) has trace zero. Hence **k is even** for an odd relation. As ρ(W)≤α^length(W), any hyperbolic odd principal word has length at least arcosh(n²−1)/a. This exceeds the all-word sharp bound J(n) by (log 2)/a+o(1). The parabolic alternative has length at least n. No positive nonidentity elliptic occurs at large n. This argument also bounds projective words since negating W preserves its reduction modulo two.

Let X be any positive cyclic digit product of marked cost L=Σ(k+1) and trace n. Repeating its digits twice gives an even run count and an alternating marked principal word of length 2L: its matrix is X² projectively and X²≡−det(X) I mod n. Both signs of its signed representative can be spelled at the same cost. If J(n)>2L−2, then for all sufficiently large n the true systole is 2L. Even shorter lengths violate the real bound. An odd competitor would have length at most 2L−1<J(n)+1, violating the odd lower bound (log 2)/a>1. This uses only strict inequalities; it also covers determinant-negative X.

## Compact parameter space for every bounded defect

Fix a sequence of distinct levels with s(n)≤J(n)+C. Ignore finitely many bounded n. A shortest relation W is hyperbolic and cyclically reduced. Write it from a translation-run boundary as a cyclic product U_e(k)=T^(ek)S, k≥1, e∈{−1,1}, of total cost ℓ=Σ(k+1)=s(n). The inequality α^(ℓ−C)≤ρ(W) follows from the principal trace bound, and the norm of U_e(k) is λ_k=exp(asinh(k/2)). Its normalized norm f(k)=λ_k/α^(k+1) is at most one, with equality only at three. In fact f(k)≤α^(−1/21) for every k≠3. The attached exact inequalities check 1, 2 and 4. The function f decreases after 4 by concavity of asinh(k/2) and f(5)<f(4). As f(k)→0, all exceptional digit magnitudes are bounded in terms of C.

Choose a maximal matching of consecutive equal-sign joins between digits which are both three (cyclically, including the last join). Let b₀ denote its size and t the number of non-three digits. Each disjoint matched pair has normalized norm at most q=√83/λ²: its squared Frobenius norm is (9−1)²+3²+3²+1=83. The checker verifies q≤α^(−2/21). Submultiplicativity for the cyclically regrouped blocks now gives t+2b₀≤21C. Remove the t exceptional digits and both endpoints of all matched edges. Every remaining stretch consists of alternating signed threes because the matching was maximal. There are at most r≤1+⌊21C⌋ such stretches and a uniformly bounded list of intervening signed digits. If no digits were removed, make one arbitrary cut. A cyclic rotation preserves trace and spectral radius.

An alternating stretch has length 2j+ε in *digits*, ε=0 or 1. After the optional single residual digit is included among the bounded matrices, its remaining signed matrix is, up to overall sign, (D M D⁻¹)^j where M=B², D is either I or diag(1,−1), and the marked cost is 8j. The spectral projectors P₊,P₋ of M have entries in Q(√13), its eigenvalues are λ²,λ⁻², and
     
    M^j / α^(8j) = P₊ + λ^(−4j) P₋.

Consequently |tr W|/α^ℓ is |F(z₁,…,z_r)| for one of finitely many polynomials over K=Q(√13,α), with zᵢ=λ^(−4jᵢ). Overall signs disappear in the absolute value. Use the compact countable set T={λ^(−4j) : j=0,1,…}∪{0}. Along any subsequence going to infinite levels, at least one z-coordinate tends to zero. Also |tr W|=|2+k n²| and 1≤|k|≤O_C(1). Passing to subsequences fixes k and the finite matrix pattern. The normalized trace is ≥α^(−C), so all limiting denominators stay positive. Since exp(2 arcosh(n/2))/n²→1, we obtain
   
    α^d = |k| / |F(z)|     with z∈T^r, at least one coordinate zero.

This proves the field assertion and countability. For the topological bound, restrict the domain to the closed subset with |F|≥α^(−C) and at least one zero coordinate. The map a⁻¹ log(|k|/|F|) is continuous there. In T^r every point of its j-th derivative has at least j zero coordinates, by induction on j using disjoint neighborhoods of its nonzero coordinates. Thus the (r+1)-st derivative is empty. For a continuous map on a compact metric space H, (f(H))′⊆f(H′) by taking a convergent subsequence of preimages of distinct points, and the inclusion iterates. Finite unions preserve this bound. For limits d≤C even with defects occasionally above C use C+1 as the initial tolerance. E is closed on bounded intervals by the diagonal construction with strictly increasing levels, and nonnegative by the all-level bound. This proves the stated rank, compactness, and empty interior.

## Realizing the tenfold derived point

Take eleven short digits with even nonnegative gaps g_i of ordinary threes, form X=A B^(g₁)⋯A B^(g₁₁), and set S=Σg_i, L=33+4S and n=tr X. In an orthonormal eigenbasis of B diagonalizing it as diag(λ,−λ⁻¹), put H=[[x,z],[z,y]] for A. Here x=λ−λ²/(1+λ²)>2 and z²=1/13. Write v_i=λ^(−2g_i). Then

    n/α^L = α^(−33) G(v),      G(v)=tr ∏[H diag(1,v_i)].

This polynomial is multi-affine, G(0)=x^11, and every partial derivative at the origin equals z²x^9>0 by following the single second-eigenline index around the cyclic product. These strict signs persist on a small closed nonnegative cube. All its coordinates of the form λ^(−2g) are achieved by even gaps. As n→∞, the defect of the length-2L relation tends to
     
    d(v)=−2 log(G(v)/α^33)/a.

At the origin this is d₁₁∈(1.925,1.926), strictly between zero and two. Take the cube sufficiently small that d(v) stays in (1.925,1.926). The approximation error in 2L−J(n)=d(v)+O(n^(−2)) is uniform there. Thus whenever all gaps are sufficiently large, the even-length criterion proves s(n)=2L. Along each convergent gap sequence with at least one infinite gap, d(v) is consequently an actual element of E∩[0,1.926].

If at least h+1 coordinates are zero, its d(v) belongs to the h-th derived set of this bounded portion of E. At h=0 the previous limit construction applies. For the inductive step approach one zero coordinate by decreasing permitted positive numbers while leaving h others zero. The approximants are pairwise distinct by the strict partial derivative and belong to the preceding derived set. Taking all eleven zero coordinates gives h=10.

## Many distinct levels and a measurable loss in the first signed rank

Choose 1<b₀<2 with γ<2/(11 b₀). Take the gaps strictly increasing, even, and in [M,b₀ M] where M→∞. Their number is ≫_(b₀) M^11. We verify that their traces are all distinct once M is large. Uniformly,

    n/λ^S = x^11 + z²x^9 Σ_i λ^(−2g_i) + O(λ^(−4M)).

Different total gap sums S yield disjoint trace ranges, since n/λ^S→x^11 uniformly. For two different gap sets with the same S let h be the smallest exponent where membership differs. The first differing term in the two linear sums has size λ^(−2h). The remaining possible even exponents together change it by at most λ^(−2h) λ^(−4)/(1−λ^(−4)), which is less than one percent. Since h≤b₀M<2M, the polynomial remainder o(λ^(−2h)) cannot cancel the difference. Increasing gaps fix the cyclic ordering, so distinct sets give distinct moduli.

We have n≤C₀ λ^(11 b₀ M) with an absolute C₀ and n→∞ uniformly. Taking M=⌊log(X/C₀)/(11 b₀ log λ)⌋ gives at least c_γ(log X)^11 levels below X. For these levels |d(v)−d₁₁|=O(λ^(−2M)), and the additional J error is O(n^(−2)). Since γ is strictly below 2/(11 b₀), the desired n^(−γ) bound follows, with unit constant eventually.

Each selected half has distinct gaps, so its cyclic unsigned marked period is exactly L. Reversal gives a second inequivalent cyclic pattern: the successor of the unique smallest gap is the second-smallest in the forward pattern and the largest in the reverse. Both half products have trace n because each digit matrix is symmetric and cyclic rotation preserves trace. In each pattern, two initial translation signs and L cuts give 2L different integral projective endpoints of length L. For clarity, moving each rotation to the right gives a positive unimodular shear word P, possibly followed by S, up to the reflection diag(1,−1). The entry signs distinguish reflection and residual parity. Within each class the uniquely decoded shear runs recover each translation and each rotation, including a cut at a rotation. This is the half-spelling injection detailed in one-long-run-first-spheres.md; it uses only alternating signs, digits at least two, and both shears present. Hence the 4L endpoints from the two patterns are distinct.

Each endpoint has a distinct partner in the union of the two patterns, obtained from the second half of its repeated shortest relation. Since the number of rotations in the half is odd, the partner is σ(x)⁻¹ for the translation reflection σ, an involution which reverses the cyclic pattern. A fixed endpoint would imply the integral full relation were the identity, contrary to its hyperbolic trace. These give 2L disjoint projective pairs. Both signs of each endpoint are attained at length L, giving 4L disjoint signed pairs. Their images cannot have appeared at an earlier radius since that would yield a nontrivial relation shorter than 2L. Additional identifications, if present, only increase the loss. Thus the very first signed rank misses at least 4L vertices.

At the concrete modulus 4445949112693328423888369777121134008633492728852662115835271976619155950 the signed ball first changes at radius 561. The checker constructs 2,244 pairwise disjoint signed identifications there by cutting the two exact cyclic words, taking their actual integral matrices and comparing their residues. It proves the numerical strict systolic cutoff by integer powers. It also separates all 4,368 choices of eleven distinct gaps from 32,34,…,62.

The integral checker verify-systolic-defect-ranks.cjs verifies the algebraic constant bounds, finite effect of word parity, exact digit traces, and an explicit eleven-gap family of distinct integral half endpoints. The compactness, counting, and all-level rank arguments above are separate from finite checks.

## The full spectrum reaches every finite rank

For any fixed integer m≥2 replace eleven by m throughout the positive digit construction. Let d₁=−2 log(x/α³)/a. At the origin the limiting *candidate* defect is d_m=m d₁. Its m single-coordinate derivatives come from z²x^(m−2)>0 in the normalized trace, so they are strictly nonzero on a small cube for each fixed m. When m grows, the candidate relation of length 2L need not be shortest. Its possible integer shortening suffices.

Indeed, at each level 0≤2L−s(n)≤2L−J(n). In a small cube around the origin and for large n, the right hand side is at most d_m+1. Put B_m=⌊d_m+1⌋. For any point v in that cube with at least one infinite gap, choose actual levels exhausting the infinite gaps and pass to a subsequence on which the integer shortening is constant. Their exact defects have a finite limit in E. Hence the continuous candidate limit d(v) belongs to the finite union

    H_m = ⋃_(b=0,…,B_m) ((E∩[0,d_m+1])+b).

The previous strict derivative induction inside H_m yields d_m∈H_m^(m−1). Derived sets commute with finite unions and translations. Thus for some integer b_m with 0≤b_m≤⌊d_m⌋ one has

    e_m=m d₁−b_m ∈ E^(m−1).

This conclusion is about the *true shortest length at each level*. It does not assume that the candidate digit relation was itself shortest. Any bounded neighborhood has finite derived-set height by the compact parameter theorem. Therefore e_m→+∞: otherwise a bounded subsequence of points of arbitrarily large rank would contradict that local bound. It follows that every finite derivative E^(j) is unbounded, whereas E^(ω)=⋂_j E^(j) is empty. In the one-point compactification +∞ survives every finite stage because arbitrarily high-rank points escape any compact interval. It is the unique point at the ω stage. The next derivative is empty.

The residues of e_m modulo one also determine the distribution of this escaping sequence. In Q(√13) one has x=1+5/√13 and N(x)=−12/13. The positive real α is an algebraic unit, satisfying α⁸−3α⁴−1=0. If d₁=p/q were rational, the identity x^(2q)=α^(6q−p) in K would equate an element of nonunit rational absolute norm to a unit, a contradiction (apply the norm from K to Q). Thus d₁ is irrational. For every nonzero integer h the geometric sums of exp(2π i h m d₁), divided by their length, tend to zero, since their denominator 1−exp(2π i h d₁) is nonzero. The ordinary Fourier criterion for equidistribution proves that the fractional parts of e_m are equidistributed mod one. Every finite derived set contains a tail of this sequence.

Finally, for any m≥2 and C>m d₁ the separated-even-gaps proof gives ≫_(C,m)(log X)^m levels n≤X with s(n)−J(n)≤C. Indeed, the normalized trace polynomial now has leading linear coefficient z²x^(m−2), the same separation from even distinct gaps, and uniform limiting candidate defect d_m. The exact defect is bounded above by the candidate. Conversely at any fixed C, the compact parameter proof produces finitely many patterns and at most 1+⌊21C⌋ integral stretching parameters, each O_C(1+log X). A pattern and its parameters determine the absolute integer trace. The bounded nonzero modulus index |k| and the possible sign in |tr W|=|2+k n²| determine at most finitely many levels. Counting gives O_C((1+log X)^(1+⌊21C⌋)). Thus the growth of the polylogarithmic exponent with the allowed additive distance from the sharp lower bound is of exact linear order. For each fixed 0<γ<2/m the same lower construction puts the candidate defects within n^(−γ) of d_m, so the actual defects lie within that distance of the finite set {d_m−b:0≤b≤⌊d_m⌋} for all sufficiently large constructed levels.
