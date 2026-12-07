# Prescribed output avoidance for the cubic integer Sidon construction

Let T⊆Z be any prescribed set satisfying |T∩[−x,x]|≤D x^{1/3} for x≥1, with D fixed. The infinite integer Sidon row in DiscreteNearUniqueCubicSidon.md can simultaneously satisfy

    (A+A+A) ∩ T = ∅,
    {a+b−c : a,b,c∈A, c≠a,b} ∩ T = ∅.

The same row can exclude T from the values of any prescribed finite list of one- and two-site integer linear forms with nonzero effective coefficients, after identifying repeated variables and omitting identically zero forms. In particular A itself can avoid T, and so can its nonzero differences. This keeps positive lower cubic growth, the globally bounded logarithmic representation counts, arbitrarily small exceptional fraction of triples with nonunique outputs, and the singular endpoint tangent constraints. The density constant can depend on D and the requested exceptional fraction. T may include negative integers. Its choice must precede random sampling.

Use the same raw probabilities θ w_n. For any fixed nonzero integer coefficients u,v and integer t the shell proof in the previous note in fact gives

    K_{u,v}(t)=Σ_{ua+vb=t} w_a w_b ≤ C_{u,v}(1+log(2+|t|))^{-16}.

Indeed a largest shell R must have R≥c_{u,v}|t| for large |t|, up to harmless rounding; sum (1+j)^{-17} on that tail. The individual weights likewise satisfy w_n≤C n^{-1/3} for n≥1. For any set of M distinct positive indices their total weight is O(1+M^{2/3}), by rearranging this elementary decreasing majorant.

First allow an arbitrary finite set S of M target integers. Let H_S count the raw ordinary and proper signed representations with output in S, counting each unordered positive pair only once. Uniform triple bounds show that the expectation from three distinct sites is at most C θ³ M. Representations with two distinct sites have expectation bounded by C θ² times a finite sum of Σ_{t∈S}K_{u,v}(t), with nonzero fixed coefficients. These sums are o(M) uniformly over the locations of S: outside any fixed interval their supremum tends to zero, and the interval costs O(1). Ordinary triples on one site add O(θ(1+M^{2/3})). Thus

    E H_S ≤ C θ³ M + o_θ(M)      (M→∞),

with bounded expectation when M is bounded. This refers to the whole infinite raw sample, even for proper signed outputs.

The weighted completion sum conditional on any nonempty prescribed subset of the sites in a representation is O(1+M/(1+log(2+M))^{16}), uniformly in the forced sites. For one site fixed in a three-distinct-site record, bound the remaining sum by Σ_{t∈S}K_{u,v}(t−w) for the appropriate integer shift w. At most 2√M+1 targets satisfy |t−w|≤√M; all others cost O((1+log(2+M))^{-16}) each. With one free site left, each target gives at most one possible location and different attainable target values give different locations, so their total weight is O(1+M^{2/3}). With no sites left there are only a bounded number of choices for roles and target. These bounds also cover repeated-site records. The exact-intersection covariance estimate from the preceding paper consequently gives

    Var(H_S) ≤ C (1+M)²/(1+log(2+M))^{16}.

Choose C₀≥3 at least the largest sum of absolute coefficients among the finitely many additional forms. For dyadic N let S=T∩[−C₀N,C₀N] so M≤C₀^{1/3}D N^{1/3}. The displayed variance is O_D(1+N^{2/3}/(1+log N)^{16}) (the majorant is increasing for sufficiently large M). Chebyshev and Borel–Cantelli show H_S≤C'Dθ³N^{1/3}+o_θ(N^{1/3}) almost surely on the dyadic sequence, then for all large N by monotonicity with an absolute change of constant.

For each additionally prescribed one- or two-site form, the very same one- and two-weight estimates give o_θ(M) expected target representations and the same variance bound. If identification of repeated sites gives a single nonzero coefficient, use the one-site estimate. Thus finitely many such constraints leave the leading C θ³ M term unchanged.

Delete the largest site of every raw target representation as well as the largest site of every raw Sidon collision. A target representation whose largest site is at most N has |t|≤C₀N. Thus H_S bounds all additional deletions through N, including any arising from competition at negative outputs. Choose θ small so C'Dθ³ plus the previous Sidon-deletion error is smaller than half the raw lower cubic mass coefficient cθ. This preserves a lower constant comparable to θ that is uniform for sufficiently small θ at fixed D. Every target representation is destroyed. The estimate for bad globally repeated triples in the retained subrow only decreases under deletions, and its denominator still exceeds a fixed multiple of θ³ N, so the earlier choice of θ can also ensure the desired exceptional fraction. All other upper and domination properties are inherited.

For example T may contain all signed cubes, any finite union of translated cubic polynomial ranges with nonzero leading coefficients, or an externally specified ordinary B₃ row together with its reflection. This result prescribes restrictions on target *integers* rather than resolving uniqueness on all integers.
