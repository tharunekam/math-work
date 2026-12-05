# An explicit cubic transition in the number of principal levels and in the actual signed first losses

Put a=log α, λ=(3+√13)/2, α=λ^(1/4), B=C₃=[[3,1],[1,0]], A=C₂, x=1+5/√13, and

    c₃ = −6 log(x/α³)/a = 0.5250834472… .
    
For the original signed modular marking write g_n for the exact sphere sizes, s(n) for the principal systole and J(n)=2 arcosh(n/2)/a. Write T=log X/log λ. For every fixed C in (c₃,0.54], the number of levels 32≤n≤X with s(n)−J(n)≤C is

    T³/36 + O_C(T²).

At C=c₃ it is T³/72+O(T²). For 0.359≤C<c₃ it is of exact order T². Thus the first cubic transition has both an explicit location and an exact coefficient at the boundary. In the cubic range, at all but O_C(T²) of the counted levels the first changed original signed sphere is at L=s(n)/2 and is **exactly g_∞(L)−4L**. Every nonsingleton first signed fiber there is a pair. In particular the sum of the actual first signed deficits over these near-optimal levels is T⁴/3+O_C(T³) above the boundary and T⁴/6+O(T³) at the boundary. The analogous projective sums have half those leading coefficients.

The companion checker verifies 30,787 distinct unordered triple parameters through gap sum 100 at each fixed total. Its physical signed BFS at n=496 finds a first change at radius 21 from 114,628 to 114,544, an exact loss of 84=4L. At n=150 the repeated-gap pattern instead loses 34=2L at radius 17. At n=152 the clustered and single-four trace twins lose 68=4L there.

## Which words can supply three independently large gaps?

Consider a sufficiently large level with ℓ=s(n)≤J(n)+0.54. Its shortest cyclic hyperbolic word has ρ(W)/α^ℓ≥α^(−0.54)>0.851. Also |tr W|<2n²−2, so the absolute trace is n²±2. Write f(k)=exp(asinh(k/2))/α^(k+1). The only digits with f(k) large enough are 1,…,5. The attached integer inequalities check that every same-sign join among these digits has normalized Frobenius norm strictly less than 0.851: for k,l the squared numerator is (kl−1)²+k²+l²+1 and the denominator before squaring is α^(k+l+2). Thus signs alternate globally and the full cyclic product consists of an even number of runs.

The integral-square-root argument from one-long-run-first-spheres.md now applies. In its positive two-shear spelling the relation has positive trace n²±2. After choosing the matching sign the integral square root is (W±I)/n of determinant ±1. Unique decoding in the free positive shear monoid forces a repeated half digit sequence (an interchange of shear names in the negative-determinant case). For a half product X of ordinary C_k its positive trace is n and its marked cost L satisfies ℓ=2L. The digits 1 and 5 each lose too much norm when doubled. In a half there can be at most five digits 2 and at most one digit 4. These necessary limits follow from f(1)²,f(5)²,f(2)^12,f(4)^4<0.851. All other half digits are threes. We allow the finite set of all such anomaly counts as an overestimate.

Arrange an anomaly sequence cyclically and put ordinary 3-gaps between its exceptional digits. Along an unbounded family of gap vectors, pass to a subsequence where each gap either stays fixed or tends to infinity. Three or more unbounded gaps split the cycle into at least three nonempty groups of exceptional digits and finite intervening threes. Diagonalization of B shows B^g/λ^g tends to the orthogonal projector bbᵀ with b a positive unit Perron vector. Hence the limiting ratio n/α^L is the product over groups of bᵀGb/α^(cost G), with G its finite digit product. The limiting defect is the sum of the corresponding negative logarithms multiplied by 2/a.

A group consisting solely of one 2 contributes d₁=−2 log(x/α³)/a=0.1750278… . Any group containing a 4 contributes at least −2 log f(4)/a>0.33, by submultiplicativity. Any other nonsingleton group contains at least two 2s and contributes at least −4 log f(2)/a>0.1968. Thus every group costs at least d₁. Three groups with even one nonsingleton or a single 4 cost more than 2d₁+0.1968>0.54. Four groups are also impossible. The unique three-unbounded-gap type in the whole window consists of **three single 2s**, with trace

    n(u,v,w)=tr(A B^u A B^v A B^w),    m=u+v+w,    L=9+4m.

Every other cyclic anomaly pattern has all but at most two gaps uniformly bounded when its defect is ≤0.54. Otherwise sequences with a third-largest gap tending to infinity would contradict the preceding argument. With m=O(log X) such patterns have O(T²) distinct parameter choices, not just O(T²) distinct moduli. Pure powers have O(T) possibilities. These counts also control their total possible contributions to first loss since each half word supplies only O(L) marked cuts and signs.

## All triples are distinguished by their unordered gaps at fixed m

In the eigenbasis of B put A=[[x,z],[z,y]], y=2−x, z²=1/13 and t=−λ^(−2), with |t|<0.092. The exact formula is

    n/λ^m = x³ + xz²(t^u+t^v+t^w)
             + yz²(t^(u+v)+t^(u+w)+t^(v+w)) + y³t^m.

The trace is unchanged under all permutations of the three gaps. Conversely, suppose two different multisets of gaps at the same m have the same trace. Let c_j be the differences of their frequency counts, and r the smallest index with c_r≠0. Remove common entries from the two multisets. At least two entries remain on each side since the sums are equal. Each uncancelled entry j therefore satisfies m−j≥r, because at least one other uncancelled entry on that side is ≥r. It follows that

    |Σ c_j t^j| ≥ (1−3|t|/(1−|t|)) |t|^r,
    |Σ c_j t^(m−j)| ≤ (3/(1−|t|)) |t|^r.

Since x>2.38 and |y|<0.39, the first bound times x exceeds the second times |y|. The two nonconstant terms cannot cancel. Thus different unordered triples at fixed m always have distinct traces, including small and repeated gaps. In the present defect window an admitted triple has J(n)>2L−1. Its Cayley square supplies a principal relation of cost 2L and hence its true s(n)=2L. Different m for admitted triples give different moduli.

## Exactly which triples matter at the transition?

When all three gaps tend to infinity the ratio n/α^L tends to x³/α⁹, so 2L−J(n)→c₃. The convergence is uniform as the smallest gap grows. For C>c₃ all triples except O_C(T²) bounded-smallest-gap choices are eventually admitted. If C<c₃ only O_C(T²) can be admitted. By the earlier two-short classification already present at C=0.359 the number in the latter interval is bounded below by a positive multiple of T².

At the exact transition order the gaps u≤v≤w. For sufficiently large u the sign of Σt^g is the sign of t^u, with magnitude at least (1−2|t|)|t|^u. The pairwise terms are O(|t|^(2u)) and the conversion from n to exp(arcosh(n/2)) costs O(n^(−2)) in the normalized ratio, which is O(|t|^m). The sign of the deviation in the normalized trace from x³/α⁹ is therefore the sign of t^u even after this conversion. Exactly the triples with **even smallest gap** are admitted, apart from O(T²) choices.

The quantity log n is m log λ+O(1) uniformly on all these triples: the product has positive entries and each ratio B^g/λ^g has a uniformly positive upper-left entry, while submultiplicativity gives the upper bound. The number of 0≤u≤v≤w with u+v+w≤T is T³/36+O(T²), by volume of the ordered simplex or elementary summation. Requiring u even takes half the leading term. For example, translating all three coordinates by one exchanges the strictly positive odd-smallest and even-smallest regions except at the boundary, changing the total by three, with O(T²) discrepancy. Replacing T by T+O(1) also costs only O(T²). This proves the modulus counts.

## Physical first fibers and their fourth-order aggregate

Apart from O(T²) parameter choices the three gaps are distinct and no other admissible half pattern occurs at the same modulus. Indeed all other admissible parameter choices together number only O(T²). With fixed m the unordered triple is unique as shown above. Its six orders give two inequivalent oriented cyclic patterns, related by reversal. Each has primitive unsigned period L since the three gaps are distinct. For each pattern the L cuts and the two choices of initial translation sign give 2L different integral projective endpoints. The two patterns are disjoint by marked positive-shear decoding (one-long-run-first-spheres.md). Every collision in the radius-L integral ball splits a shortest relation into two such halves. Conversely each cut yields a collision. The partner is x⁻¹ if the half has even rotation count and σ(x)⁻¹ otherwise, for the translation reflection σ. The number of rotations is fixed by m and is the same for both cyclic orientations. The partner maps are involutions and have no fixed points here, as the full difference has nontrivial hyperbolic trace. Thus the 4L projective endpoints make 2L pairs. Both signed lifts are attained at the same cost, giving **4L actual signed deficits** and no other first identifications at these moduli.

For the aggregate estimate exceptional levels cause an O(T³) error: all incidences with their non-generic half patterns have at most O(T²) parameter choices, each with O(T) possible cuts, and at most one generic unordered triple per such level. The same applies to repeated or bounded gaps. Over the full ordered simplex Σm=T⁴/48+O(T³), by summation of the preceding degree-three count or direct integration. (Its leading term is the number T³/36 times mean 3T/4.) The main signed loss 4L=36+16m therefore sums to T⁴/3+O(T³). At the boundary the even-smallest restriction halves the leading weighted sum as well. The result refers to the exact original signed spheres and is compatible with the effective quasipolynomial theorem for fixed tolerances.
