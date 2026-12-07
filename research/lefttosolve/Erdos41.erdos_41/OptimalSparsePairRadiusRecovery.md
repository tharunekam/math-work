# Optimal-order sparse observations determine every finite ordinary B₃ parent

For an unknown n-site ordinary B₃ set A⊂ℕ, keep each distinct value of A+A independently with probability p, producing the unmarked set T. There are absolute constants such that **p≥C log(n/δ)/n suffices to recover all original positions with probability at least 1−δ**, uniformly in A and its diameter. The recovery rule takes a smallest-cardinality ordinary B₃ set B⊂ℕ whose pair sums contain T. With the stated probability A is its unique answer. Knowing n, p or the missing entries is unnecessary. The expected number of observed values is O(n log(n/δ)) at this threshold. Consequently the same number determines every radius and centre in the finite game of ZeroSumGameOnRadii.md, even for arbitrarily distant centres. This is a finite identification theorem. The unrestricted mathematical question of game decay is still open.

For example, for n≥8 it suffices that pn≥32 log(6n⁵/δ). The estimate concerns the regime in which the displayed p exists. Conversely, for any fixed ε>0, pn≤(1−ε)log n permits no uniformly successful arbitrary decoder as n→∞, even if n and an explicit 2n-site candidate universe are supplied. The two bounds match in order, not in leading constant. The sparse minimization here can be exhaustive. The earlier polynomial-time decoder in ThinnedPairRadiusReconstruction.md has the larger retention requirement p²n≫log n.

## Every alternative loses proportionally to its missing original sites

Fix another ordinary B₃ set B of size m≤n, and put k=|A∖B| and ℓ=|(A+A)∖(B+B)|. Then

    ℓ ≥ nk/32    (n≥8).

When ℓ≥n²/32 this is immediate. Otherwise write e_a for the number of absent sums in a+A. Sidon uniqueness gives Σ e_a≤2ℓ. The two smallest deficiencies, attained at distinct a<b, have sum at most 4ℓ/n<n/8. More than 7n/8 sites x have both a+x,b+x∈B+B. Thus d=b−a is a native gap v−u of B: otherwise the sharp nonnative bound (2m+1)/3 is exceeded. By the exact native slice, x+t∈B for each of the aligned sites, where t=a−u.

Let C denote those aligned x and w their number. If t≠0 then 2t+(C+C)⊂B+B. Since C+C⊂A+A, at most n of the binom(w+1,2) translated sums are in A+A, by its clean peak bound at 2|t|. Thus |(B+B)∖(A+A)|≥binom(w+1,2)−n>n²/32 for n≥8, w>7n/8. The reverse one-sided loss cannot exceed ℓ because |B+B|≤|A+A|. This is a contradiction. Hence t=0, k≤4ℓ/n, proving even ℓ≥nk/4 in this second case. The original nonnative separation, including doubles, is in SharpUnsignedPairCodegree.md. This argument extends the equal-cardinality two-star inverse of ExactPairSumSupportDistance.md to every smaller explanation.

## Count observable patterns without a diameter bound

Fix the common set C=A∩B, so that at most k alternative coordinates are unknown. For a nonempty B one can fill the k remaining slots with repeated entries of B if necessary; this does not change its support. A candidate with B empty has the empty pattern, already realizable with extraneous sufficiently distant coordinates when k≥1 and C is empty. For each s∈A+A, its membership in B+B is automatic when s∈C+C, and otherwise equivalent to at least one equality of the forms

    y_i+c=s    (c∈C),       y_i+y_j=s    (i≤j).

There are at most 2n⁴ affine hyperplanes in the k unknown real coordinates. Every realizable family of tight hyperplanes has an intersection described by at most k of those equations: retain a basis of their normals; consistency at the given point ensures the corresponding affine equations imply all the other tight equations. Conversely any candidate hyperplane containing this affine intersection was already tight, since the given point is in the intersection. Thus the family of tight equations, and therefore the covered subset (B+B)∩(A+A), is determined by a list of at most k hyperplanes. The number of different observable patterns is at most (2n⁴+1)^k. There are at most n^k choices for the k omitted sites of A. For fixed k≥1 the total is at most (3n⁵)^k. This estimate also bounds integer inputs because all resulting patterns are among the real ones. Only the distance argument uses the B₃ constraint.

For a competing pattern, every one of its at least nk/32 missing sums must go unobserved if it is to contain T. Independence bounds its probability by exp(−pnk/32). A union bound over k≥1 gives

    P(any competing explanation of size ≤n)
      ≤ Σ_{k=1}ⁿ [3n⁵ exp(−pn/32)]^k ≤ δ

under the displayed sufficient condition. At k=0, B contains A and m≤n already implies equality. A smallest explanation is a finite computation on ℕ: for nonempty T every site of a smallest candidate occurs in an observed sum, hence is at most max T. The empty data admit the empty explanation. This search can be computationally expensive even though its information bound depends only on n.

The same pattern argument gives a uniform margin after thinning. If pn≥512 log(6n⁵/δ), all competitors simultaneously lose at least pnk/64 *retained* values, except for probability δ. For a fixed pattern use the Bernoulli lower-tail bound exp(−pℓ/8) at half its mean, then use the same geometric sum. Consequently further symmetric corruption of fewer than pn/128 received entries still permits unique recovery by seeking the smallest B₃ explanation that misses at most the known error budget from the received set. The true parent can miss only inserted values; a competitor already missed at least pn/64 before corruption.

## Why fewer observations cannot work uniformly

Choose A uniformly among the n-site subsets of a *known* ordinary B₃ universe U having 2n sites, for example distinct powers of four. Each observation identifies its pair of U sites uniquely. The random observed strictly distinct pairs and doubles are therefore independent Bernoulli samples of the complete graph on the true n sites, including one loop per site. Let Z count the sites incident to no sampled pair. Then

    E Z=n(1−p)^n,
    Var(Z)/(E Z)² ≤ 1/E Z + p/(1−p).

Two distinct sites have 2n−1 different incident candidate values between them, giving the covariance term. In the lower regime p→0, E Z→∞ and the second-moment bound gives Z>0 with probability tending to one. Conditional on a particular observed set, its likelihood is the same for every n-subset of the known universe containing all observed endpoints: there are always binom(n+1,2) candidate pair values and the actual retained set is prescribed. The posterior on these extensions is uniform. When Z>0 there are at least n+1 extensions, so the optimal average probability of exact recovery tends to zero. In particular some input defeats any proposed uniformly successful rule.

## Finite audits

checks/verify_optimal_sparse_pair_game.js exhausts all 64 and 1,024 sampling patterns of two compact example rows over their entire relevant nonnegative coordinate ranges, testing 130 and 20,854 possible alternative site subsets. It records uniqueness at every sample size and confirms that an unobserved site always permits ambiguity. It verifies the affine-basis determination on 6,561 lattice assignments to two fresh coordinates with seventy candidate equations, and checks the linear loss inequality on 962 finite comparisons from 8 to 20 true sites. receipts/optimal-sparse-pair-game.json contains the exact results. The logarithmic probability threshold is proved by the counting argument, independently of these small examples.
