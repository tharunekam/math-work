# One scalar probe for all genuine vector-valued physical models

For fixed h≥2, n≥1 and d,ε>0, all separately h-Freiman functions on any S⊂F_p^n of density d admit a **common** power-width nonwrapping physical partition and bounded model lists, simultaneously, even if the codomain and the space of genuine functions both grow without bound with p. Only one scalar invocation of Gowers's Theorem 16.2 is necessary. On a retained subset of some true equal-side box B with the same positive ordinary step on each axis, every such function agrees with one multiaffine polynomial specific to that function. The common positive density is at least (d−ε)/Q with the scalar list bound Q. One may take any 0<ε<d.

The scalar input and its proof from the actual separately Freiman weighted quadruples are explained in gowers-product-property-and-joint-universal-physical-charts.md. See also Gowers, *A new proof of Szemerédi's theorem*, §16, [pp.567–568](https://www.cs.umd.edu/users/gasarch/TOPICS/vdw/sz-thm-gowers-proof.pdf#page=103). The one-probe lifting argument below is independent of that input and works with any scalar box theorem having its stated uniformity.

## Universal vectors and candidate interpolation mistakes

Let V be the F_p-linear span of formal symbols e_x for x∈S, quotiented by every original balanced one-row h-sum relation. Set F(x)=[e_x]. This V has finite, unrestricted dimension ≤|S|. Every genuine output g, in every F_p-vector space, factors through F by a linear map. Write m=2^n and define the true monomial vector z(x)=(∏_(j∈J)x_j)_(J⊂[n])∈F_p^m.

Fix an integer side length l and an upper bound H on the positive ordinary step. At a site x, at most H l^n equal-side boxes with such a step contain x: the step and the coordinate positions of x uniquely determine their starts. In one such box let A be any ordered tuple of at most m genuine sites with independent monomial vectors. Whenever z(x) lies in their span, its coefficients a_u are uniquely determined **from the physical coordinates**, independently of F or the random probe. Form the vector
\[
 d_{x,A}=F(x)-\sum_{u\in A}a_u F(u).
\]
At x there are at most (m+1) H l^(n(m+1)) candidate nonzero vectors, counting all such boxes and all tuple lengths. Repetitions only weaken this upper bound.

Take a uniform random scalar linear form λ:V→F_p. It kills each nonzero candidate with probability exactly 1/p, including when the dimension of V is very large. By the union bound and then averaging over original sites, there exists a single λ such that the number of x∈S admitting **any** invisible false interpolation is at most
\[
 |S|\,(m+1) H l^{n(m+1)}/p.
\]
Remove those sites once. For every other x this probe simultaneously certifies correct interpolation for *every* eligible box and genuine independent anchor tuple therein. In particular subsequent selection based on λ does not condition away the bound.

## The larger parent width pays for a single probe

Use the scalar box theorem's uniform constants at tolerance ρ=ε/8 and γ=1/2, and choose a>0, Q≥1 such that for all sufficiently large p it yields (up to total global and local volume loss 2ρ) parent boxes of width at least p^a, with at most Q physical multiaffine options per box. These constants are fixed *before* λ. The preceding common-step ordinary rectification gives, after o(p^n) extra site loss, ordinary parent subboxes of width at least p^δ for δ=a/5, still retaining the same lists. Their positive common steps are at most 2p^(1−δ) simply because p contains at least p^δ consecutive progression sites.

Set H=floor(2p^(1−δ)), and set l=floor(p^(δ/(2n(m+1)))). The bad-site fraction above is at most 2(m+1)p^(−δ/2), hence o(1). Choose a single suitable λ first, then apply the scalar theorem to the genuinely separately Freiman scalar map λ∘F on S. Its actual ordinary parent boxes obey exactly the same H as anticipated. Tile each parent by side-l boxes using its existing step; dropping the bounded final tails loses O_n(l/p^δ) of total volume. For fixed ε all losses, including the initially removed bad sites, total <εp^n for sufficiently large p.

The positive-step restriction is essential to this count: on arbitrary modular steps ranging over all p possibilities one scalar could cost a full unit of probability in the union bound. Keeping the step of the larger ordinary parent while shortening its sides produces H/p→0 fast enough to pay for all interpolation anchors.

## Lift the complete scalar lists on their actual sites

On each final box B and for each of its Q scalar polynomials q, let D be the retained genuine sites where q(x)=λ(F(x)). Choose anchor sites A⊂D whose monomial vectors form a basis of the span of z(D). There are at most m. Each x∈D satisfies
\[
 \lambda(F(x))=q(x)=\sum_{u\in A}a_u q(u)=\sum_{u\in A}a_u\lambda(F(u)).
\]
As x survived the uniform test, F(x)=Σa_u F(u). Therefore a linear map defined on the span of z(A) by z(u)↦F(u), and extended to F_p^m by any basis completion, gives a single V-valued physical multiaffine polynomial on ALL of D. Composing with the universal realization maps gives every genuine output at once. Repeat on each of the at most Q classes. The lists cover every retained genuine site. Empty classes can be ignored.

Thus one gets a common chart D of relative density at least (d−ε)/Q on one final box, and the same scalar list count Q throughout the almost-complete covering. The final side exponent may be taken as δ/(3n(2^n+1)) after integer rounding, with no iteration depending on a Freiman rank, the dimension of V, the number of outputs, or even the number of basis sites in V. The proof does not infer a global polynomial or a single model for all sites of each box.

## Exact finite calibration

In the original two-digit set \(A=\{0,1,3,4\}\) the upper-block indicator preserves all two-sum relations over primes greater than 8. The three possible integer sums, indexed by the number of upper-block sites, occupy disjoint intervals [0,2], [3,5] and [6,8]. On \(A^2\) take the genuine vector of the two coordinate block indicators. The reproducible exact checker in checkers/one-scalar-physical-interpolation.mjs enumerates all genuine independent sets of at most four biaffine monomial anchors, all test sites in their physical spans, and all scalar forms on the vector output. At p=17 and width 5 every one of the sixteen sites has all eighteen projective false directions, so every one of the 289 scalar forms misses some false interpolation at every site. At width 3 and steps up to 2 the same field and original set give 730 valid span tests, all already true. At p=251 with width 5 and steps up to 2, 39,376 span tests include 25,277 false vector interpolations, yet the single form (1,7) detects all those mistakes at every original site. The finite result is in verification/one-scalar-physical-interpolation.json. This illustrates both why shortening the physical scale matters and how a single probe can certify many more than four scalar relations at once.
