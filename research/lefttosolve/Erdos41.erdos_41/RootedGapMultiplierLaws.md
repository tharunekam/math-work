# Sum-free rational patterns seen from a typical positive site gap

Let A be an n-element ordinary B₃ subset of the integers, n≥2. Here repeated summands are allowed. Its set D of positive differences has N=binom(n,2) elements. For a positive rational λ put C(λ)=|{d∈D:λd∈D}|/N. At d∈D retain the whole multiplicative pattern S_d={λ∈ℚ_{>0}:λd∈D}. Always 1∈S_d.

## A uniform quantitative exclusion

For any finite palette S⊂ℚ_{>0}, let T(S) be the number of unordered pairs {α,β}, allowing α=β, with α,β,α+β∈S. With at most 8 T(S)n^(4/3) exceptions d∈D, the set S∩S_d is additively sum-free. The constant is independent of every numerator and denominator.

Indeed fix α+β=γ. Multiplication by γ sends each exceptional d to a distinct gap e=γd∈D for which both (α/γ)e and (1−α/γ)e occur in D. The complementary subdivision theorem applies to the entire finite row. It bounds the number of such e by 8 n^(4/3). The proof uses the B₃ triangle forced by three old gaps in a Schur relation, then the upper bound of two proper three-edge paths per ordered endpoint pair in the affine incidence graph. If α=β there are actually no exceptions, since D and 2D are disjoint. Summing over the distinct remaining addition triples proves the claim. [ComplementaryGapSubdivisions.md](ComplementaryGapSubdivisions.md)

For nonnegative weights w on S containing 1, let m be the maximum total weight of an additively sum-free subset of S containing 1. Then

    Σ_(λ∈S) w(λ) C(λ) ≤ m + (8 T(S)n^(4/3)/N) [Σw−m].

For S={1,…,K}, the maximum cardinality is ceil(K/2). The presence of 1 prohibits consecutive integers, and the odds attain the bound. At all but O(K² n^(4/3)) gaps, at most ceil(K/2) of these integer multiples occur. This statement on the proportion of exceptional gaps is uniform for K=o(n^(1/3)). More generally it suffices that the number of non-doubling addition triples be o(n^(2/3)).

For any rational t>0 with t≠1, the two tests td∈D and (t+1)d∈D succeed together at O(n^(4/3)) roots. Thus C(t)+C(t+1)≤1+8n^(4/3)/N. For example the leading constant 1 is sharp for t=3. On A={1,3,…,3^(n−1)} all pairs avoiding the top site have their tripled gaps in D. This geometric row is B₃: after cancelling common summands, a discrepancy at the least base-three exponent must use three copies on one side. Every summand on the equal-length opposite side is larger, which is impossible. Thus C(3)→1 and C(4)→0.

## Laws rooted at one uniformly sampled gap

Choose d uniformly from D. The laws of S_d lie on the compact product {0,1}^(ℚ_{>0}). For any sequence n→∞, every subsequential limit is supported on sum-free subsets containing 1: each fixed addition pattern has probability O(n^(−2/3)), and there are only countably many such patterns. The conclusion holds for arbitrary diameters. For an infinite row this particular law samples the internal gaps of each finite row. A full difference sampled by its numerical size can have endpoints arbitrarily far outside a chosen prefix.

There is an exact change-of-root identity for every bounded function f on patterns and every λ∈ℚ_{>0}:

    E[1_{λ∈S_d} f(λ^(−1) S_d)] = E[1_{1/λ∈S_d} f(S_d)].

On the left take the new root e=λd. It ranges bijectively over the old gaps e for which e/λ∈D, and S_e=λ^(−1)S_d. The identity passes to every limit first for functions of finitely many coordinates, then for bounded Borel f by the monotone class theorem. In particular C(λ)=C(1/λ), and the equality couples the whole patterns viewed from the two roots.

The pair correlations also satisfy an exact positive-semidefinite constraint. For every finite family q_i∈ℚ_{>0} and real weights a_i,

    Σ_(i,j) a_i a_j C(q_i/q_j) = (1/N) Σ_(x∈⋃q_iD) [Σ_i a_i 1_{x∈q_i D}]² ≥ 0.

Both multiplier-return identities survive passage to any subsequential limiting law. Every finite weighted sum-free inequality therefore holds simultaneously for the limiting correlations, including along rows with no convergent physical density. These necessary conditions do not classify all realizable limiting laws. For near-invariance of an entire finite list of scales there is a separate stronger criterion involving the ordinary additive B₃ property of a signed multiplicative subgroup. [RationalGapPaletteEquivalence.md](RationalGapPaletteEquivalence.md)

This is a discrete consequence for finite projections of a physical B₃ row. It supplies no contradiction for every possible cubic-growth row and leaves the unrestricted Erdős 41 target open.
