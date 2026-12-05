# A uniform finite obstruction to logarithms on affine field lines

For every positive real D and every fixed positive integer r there is an integer K(D,r) with the following property. A strictly increasing row of K nonnegative integers satisfying aᵢ≤D i³ at all ranks i=1,…,K cannot be covered by r logarithmic affine-line constructions, even when each construction chooses its own fields, direction, generator and translation. For one such construction, choose fields F⊆E, a nonzero t∈E, and a line L=b(θ+F) with b≠0 and θ∉F. Every index assigned to it must satisfy t^aᵢ∈L and give a distinct point of L within that construction. The ambient degrees may be arbitrarily large. No B₃ assumption on the row is needed.

An exponent shift replaces L by a nonzero scalar multiple of L. A dilation inside the exponent replaces t by its corresponding power. Standard cyclic Bose–Chowla logarithms and invertible affine output maps fit this model directly. A noninvertible multiplier applied to the output logarithms instead uses the finite-phase reduction in [BoseChowlaIntegerThreading.md](BoseChowlaIntegerThreading.md). The [earlier characterization of bounded cubic Bose covers](BoundedBoseCoverCharacterization.md) is stronger for cubic Bose clouds themselves. The extension here allows arbitrary fields and degrees, and also gives the general Sidon recurrence-zero-set criterion. This conclusion concerns a bounded number of affine-line constructions. The Erdős problem also ranges over integer rows without such a representation.

## The exponent set on one line

Suppose t has infinite multiplicative order. Set S={n≥0 : tⁿ∈L}. In characteristic zero S is finite. In characteristic p>0 it agrees, up to finitely many elements, with a finite union of sets of the form

    {c₀+c₁ qᵏ : k≥0} ∩ ℕ,

where c₀,c₁ are rational, c₁>0, and q is a positive power of p. In particular |S∩[0,X]|=O(1+log(2+X)), with a constant depending on the model. The same bound holds in every interval of length X uniformly in its starting position, since the consecutive spacings on each ray grow geometrically.

First, S is a Sidon set. If n₁+n₂=n₃+n₄, write each t^nᵢ=b(θ+xᵢ), xᵢ∈F. Multiplying and canceling b² gives

    (x₁+x₂−x₃−x₄) θ +(x₁x₂−x₃x₄)=0.

Independence of 1 and θ over F gives identical monic quadratic polynomials with roots (x₁,x₂) and (x₃,x₄). The unordered exponent pairs agree because powers of t are distinct.

If S has at least three elements a<b<c, the affine dependence of their three powers gives t^(c−a)−u t^(b−a)+(u−1)=0 for some u∈F. Thus V=F(t) has finite dimension d≤c−a, and L lies in V because two points in V span it over F. This step allows arbitrary ambient extension degrees.

Choose a basis of V modulo the one-dimensional direction of L. Membership in L is given by d−1 affine linear coordinate equations λⱼ(tⁿ)−bⱼ=0. Over the rational function field F(Y), consider their single encoding

    U(n)=Σⱼ Yʲ (λⱼ(tⁿ)−bⱼ).

Its zero set is exactly S. All the sequences λⱼ(tⁿ) satisfy the recurrence defined by the minimal polynomial of t over F. Multiplying that annihilator by (X−1) also annihilates constant sequences. This gives a recurrence for U of order at most d+1. This argument allows inseparable minimal polynomials and arbitrary base fields.

In characteristic zero, Skolem–Mahler–Lech makes the zero set a finite union of arithmetic progressions and finitely many points. Each infinite arithmetic progression contains a nontrivial three-term progression arbitrarily far from the origin, which violates the Sidon property. In positive characteristic use Derksen's theorem on zero sets. Up to finitely many exceptions, S is a union of progressions and finitely many elementary p-nested sets. An elementary set has the form

    {c₀+Σⱼ cⱼ q^(kⱼ) : kⱼ≥0} ∩ ℕ

with the usual integrality conditions, all cⱼ nonzero, and at least one cⱼ positive. The finite exceptions cannot repair a component with at least two summands. Choose a positive-coefficient coordinate and a second nonzero coordinate. Fix all other coordinates and take two distinct exponents for the second coordinate. Choose two consecutive exponents m,m+1 for the positive coordinate with m sufficiently large. All four values are positive and beyond the finite exceptions. The positive displacement can be made larger than the absolute second displacement, so the four values are distinct and their opposite corners have equal sums. This contradicts Sidon. Progressions are excluded as before, leaving exactly the stated order-one shapes.

Derksen's definitions 1.5–1.7 and theorems 1.1 and 1.8 provide the recurrence-zero-set input. The argument eliminating higher-order components uses only the Sidon equality. [H. Derksen, *A Skolem–Mahler–Lech theorem in positive characteristic and finite automata*, Inventiones mathematicae 168 (2007), 175–224](https://doi.org/10.1007/s00222-006-0031-0).

## Passing from all finite rows to one fixed line per color

More generally, let H(i) be any finite deadline at each rank for which liminf log(2+H(i))/i=0. Suppose there are arbitrarily long rows below these deadlines admitting r constructions. Restrict rows to initial segments, discard empty ranks and use finite branching of the integer entries and the r color choices. A diagonal subsequence has a common fixed initial segment of any prescribed length, in both its entries and colors. Write a₁<a₂<… for its limiting row. Choose a nonprincipal ultrafilter on this subsequence and form the ultraproduct of the field pairs and line parameters for each of the r colors. Missing colors in individual finite models may be filled by any unused affine field line.

For each fixed i the equality t^aᵢ∈L for its color holds eventually and therefore in its ultraproduct. For two fixed distinct indices of the same color their powers stay distinct. A color used infinitely often must have t of infinite multiplicative order. Apply the one-line result inside each such pair of ultraproduct fields. The other colors collectively contribute only finitely many indices. All aᵢ consequently lie in a finite union of sets of size O(1+log(2+X)) up to X. At X=aᵢ≤H(i) this gives i≤C(1+log(2+H(i))), contradicting the deadline hypothesis along its subsequence. The contrapositive proves the finite cutoff, in particular for H(i)=⌊D i³⌋.

For rational computable deadlines this proof even ensures a terminating, generally impractical way of finding a cutoff. For each rank n, enumerate all bounded rows and colorings. Their realizability is a finite disjunction of first-order sentences in r independent field pairs with parameters existentially quantified. The field-pair axioms are recursively enumerable. Dovetail ordinary first-order proof searches for the negations for every n. At least one negation holds in all models by the compactness conclusion, so completeness guarantees that its proof is eventually found. This provides no practical numerical bound.

## Sharp size in characteristic three

Let E=𝔽₃(y) and F=𝔽₃(y³−y). Write x=y³−y. The polynomial T³−T−x has root y and F has three distinct embeddings of E over it, given by the translations y↦y+c for c∈𝔽₃. Therefore [E:F]=3. The element y has infinite multiplicative order. Iterated cubing gives y^(3ᵏ)=y+Σ_(j<k) x^(3ʲ). Its exponent set on the line y+F contains every 3ᵏ. This realizes logarithmic order in a cubic extension. For this example the selected exponents themselves form a B₃ set: any equality between sums of three powers of 3 either has all multiplicities below 3 on both sides and follows from base-3 uniqueness, or one side consists of three identical terms, whose canonical expansion has digit sum one and forces the same behavior on the other side.
