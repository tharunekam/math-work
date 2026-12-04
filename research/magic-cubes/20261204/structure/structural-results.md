# Additive grids of nine cubes

## Reindexing

Let the semimagic cell coordinates be r,c in F₃ and put u=r+c, v=r−c. The coordinates give a bijection. In the new array X, both diagonal directions have line sum S. Write Rᵤ,Cᵥ for its row and column sums. The four lines through (u,v) account for every other point once and this point four times, so

    Rᵤ + Cᵥ + 2S = 3S + 3Xᵤᵥ.

In particular Xᵤᵥ=Xᵤ₀+X₀ᵥ−X₀₀ over the integers. Conversely each old row and column traverses each additive index exactly once, giving the same sum in every case.

## Branch permutations of a fixed triple

Fix distinct rational r₁,r₂,r₃, and let T comprise rational t for which all three t−rᵢ are positive rational cubes. If T is nonempty, no difference rⱼ−rᵢ (j≠i) is a rational cube. Such a difference, together with the two nonzero cubes at any t in T, would contradict Fermat’s theorem for exponent 3 after clearing denominators.

Let m be a rational projective linear permutation of {∞,r₁,r₂,r₃}. Assume that m(∞)=rₖ is finite and that both t and m(t) belong to T. Pick i≠k. Write rⱼ=m⁻¹(∞), rₕ=m⁻¹(rᵢ), both finite. Comparing pole, zero and value at infinity gives

    m(t)−rᵢ = (rₖ−rᵢ)(t−rₕ)/(t−rⱼ).

Hence rₖ−rᵢ is the quotient of nonzero rational cubes, a contradiction. If m fixes infinity it is affine. Any affine automorphism preserving a set of three rationals either preserves their order and is the identity, or reverses their order and is reflection about the middle one. In the latter case the three branch points are in arithmetic progression. The three positive rational cubes t−rᵢ would then be a nonconstant arithmetic progression, contrary to the classical three-cubes-in-arithmetic-progression theorem. Therefore no nonidentity branch permutation produces a second point of T.

## Excluding lines through positive distinct grids

Suppose that nine rational homogeneous binary linear forms Lᵢⱼ parametrize roots of an additive cube grid. Assume there is one common real specialization where all roots are positive and pairwise distinct. On each rectangle the two opposite cubes have the same sum as the other two. The cubes of at most four nonproportional binary linear forms are linearly independent by the Vandermonde determinant. Apply this fact to the distinct proportionality classes of the four forms. The total coefficient of each class must vanish. At the positive specialization each class must thus meet each side of the equality. Two or more classes would force two classes matched in pairs, and a matched pair in its own class must consist of identical cubes, contradicting distinctness. Thus all four forms on this rectangle are proportional. The overlapping rectangles now make all nine forms proportional. The projective parametrization is constant.

## Rank of the real root matrix

For increasing a₁<a₂<a₃, b₁<b₂<b₃ with all sums positive set fⱼ(x)=(x+bⱼ)^(1/3) on the interval of aᵢ. The quotient derivatives (f₂/f₁)' and (f₃/f₁)' are everywhere nonzero. Their ratio is

    (f₃/f₁)' / (f₂/f₁)' = ((b₁−b₃)/(b₁−b₂)) ((x+b₃)/(x+b₂))^(−2/3).

It is strictly monotone. A nontrivial linear relation between columns would produce three zeros for c₁+c₂f₂/f₁+c₃f₃/f₁, hence two for its derivative by Rolle’s theorem. Dividing the derivative by (f₂/f₁)' forces c₂=c₃=0 by strict monotonicity. Then c₁=0, proving nonsingularity.

## Small-prime lifting

Take (q,p)=(7,7) or (9,3). Cube residues modulo q form C={−1,0,1}. Let U,V be the two residue sets of offsets. If each is nonconstant and U+V⊆C, then both contain exactly two elements. In fact, two distinct translates of C can overlap in two or more elements only when their shifts differ by ±1, and in that case their intersection has exactly two elements. Thus U and V are each adjacent pairs, U+V=C, and after ordering the sums on the two-by-two block are −1,0;0,1 modulo q. In particular every residue class on either axis has an opposite-axis class across which its sum is zero. Each corresponding root is divisible by p; the cube is divisible by p³. It follows that within-class offsets already coincide modulo p³, the off-diagonal sums are zero modulo p³, and the two diagonal sums are negatives of one another modulo p³. When one axis is constant and the other has three classes modulo q, the zero class among the entries gives equality of all offsets on the constant axis modulo p³ as well.

These conditions preserve arbitrarily many primitive p-adic candidate grids. For any prime other than 3 all units in 1+pℤₚ are cubes by Hensel’s lemma. At 3 the units in 1+9ℤ₃ are cubes: the map z↦((1+3z)³−1)/9=z+3z²+3z³ is a bijection ℤ₃→ℤ₃ by Hensel’s lemma. Distinct finite integer offsets sufficiently divisible at a prescribed finite set of primes give pairwise distinct sums in all these neighborhoods after adding 1 and can have a corner exactly 1.

## A strict root spread inequality

Order the offsets increasingly and write zᵢⱼ=(Aᵢ+Bⱼ)^(1/3). Define the two-by-two matrix of adjacent mixed differences K by

    Kᵢⱼ = zᵢ₊₁,ⱼ + zᵢ,ⱼ₊₁ − zᵢⱼ − zᵢ₊₁,ⱼ₊₁.

Each Kᵢⱼ is positive and divisible by six. Positivity follows by integrating (2/9)(a+b)^(−5/3) over [Aᵢ,Aᵢ₊₁]×[Bⱼ,Bⱼ₊₁]. Divisibility follows from x³ ≡ x modulo 6. Further, K₁₁K₂₂>K₁₂K₂₁. Expand the determinant as a quadruple integral over the four adjacent intervals. In the interior, a<a′ and b<b′. The two-by-two determinant of the kernel (a+b)^(−5/3) is strictly positive because (a+b)(a′+b′)<(a+b′)(a′+b). Thus the integral is strictly positive. At least one Kᵢⱼ is at least 12. By telescoping, k=z₁₃+z₃₁−z₁₁−z₃₃ is their sum and is at least 30.

Let m=z₁₁ and t=z₃₃−m be the least root and overall spread. Put L=2m+t. Since z₁₃≠z₃₁ and z₁₃³+z₃₁³=z₁₁³+z₃₃³, strict convexity of the positive cube gives (L+k)³<L³+3Lt². Therefore

    t² > Lk+k²+k³/(3L) ≥ 30L+900+9000/L.

## Cross-axis products of gaps

Each axis has three positive gaps. Every gap d is a difference of distinct positive rational cubes. For every horizontal gap d and vertical gap e, both products below are rational cubes, so de is another such difference:

    (t+d)(t+e) − t(t+d+e) = de.

Hence every one of these fifteen coefficients has positive rank on the Fermat twist X³+Y³=nZ³. Indeed a cube coefficient is impossible by FLT exponent 3. A twice-cube coefficient would give an arithmetic progression (−y³,w³,x³) with nonzero middle term, contrary to the classical signed three-cubes-in-arithmetic-progression theorem. For all remaining n the Fermat twist has trivial rational torsion (Dasgupta–Voight, Heegner points and Sylvester’s conjecture, Section 1.1).

On either axis the three positive gaps d₁,d₂,d₁+d₂ cannot all represent the same rational cube class by FLT. In the group of positive rationals modulo cubes, suppose all six gaps belong to a subgroup of order three. Both axes then use both nonidentity classes, so one cross product has identity class. This is impossible. Thus the six gaps generate a subgroup of dimension at least two over F₃.

In the subgroup generated by 2 and 3 the only potentially permitted representatives are 6,9,12. The other possibilities are 1,2,3,4,18,36. The first two were excluded above. The four others are classical exclusions for a sum of two nonzero signed rational cubes (S. W. Dolan, On expressing numbers as the sum of two cubes, Mathematical Gazette 66 (1982), 31–38, abstract, https://doi.org/10.2307/3617304). Among products of two representatives drawn from 6,9,12 the only permitted unordered pair is 6,12. Consequently if one axis has all three gaps in the subgroup generated by 2 and 3, all three opposite-axis gaps must lie outside this subgroup. This exclusion is independent of heights.

## Independent audit of the bounded normalized graph

The normalized graph uses reduced fractions 1<x≤H with numerator at most H, where x³+y³−1 must be a positive rational cube for an edge. Each positive distinct additive grid can be normalized by its smallest root and yields a 4-cycle whenever its four axis roots have this height bound. Interior roots have no height restriction. An undirected 4-cycle needs a separate nine-distinctness check.

Reviewed rational_graph.cpp for exhaustiveness of the reduced fractions, uniqueness of unordered pairs across word boundaries, correct modular reduction with nonunit bypass, and safe arithmetic. For all 2≤H≤10000, denominators in the edge test have least common multiple less than 10⁸; each scaled numerator is less than 10⁸. N<2·10²⁴ is positive, lies within unsigned 128-bit capacity and has exact cube root test corrected on both sides. Each allowed bitset is read-only across OpenMP workers, and workers use separate edge vectors. The independent Python script verifies every retained edge using Fraction arithmetic and enumerates pairs of common neighbors. On a full positive root witness it clears denominators and checks all six line sums. The C++ file writer does not test for stream errors, so the number of verified edges in the saved file should be checked against the generator's count.

The independent implementation direct_graph_audit.cpp used no modular filters, floating point operations, or root approximation. At H=200 it checked 74,792,565 unordered pairs across 12,231 vertices by binary searching a precomputed sorted table of all possible cubed integer numerators. Its complete set of 127 edges matched the generator's H=200 endpoint set exactly. This is an independent check of the bounded search.

## Companion independent reviews

The detailed independent conic exclusion review, reflected-chord positivity calculation, projective group-law verification, and diagnosis of the 2019 claimed disproof are in quotient-review.md. The complete independent review of the z=−1/3 genus-two classification and of the earlier generator-index sieve is in independent-singular-review.md. Both are ordinary mathematical and code review. The externally computed Magma classification does not constitute a Lean kernel result.

Exact reproduction of the projective audit:

    g++ -std=c++17 -O3 cube-research/structure/projective_quotient_audit.cpp -o cube-research/structure/projective_quotient_audit
    cube-research/structure/projective_quotient_audit

    70 primes, 5224740 local bits, 5220579 finite, 125 singular fibers, 122073 conservative extra bits; all sound

Independent verification of the Reznick coefficients:

    python cube-research/structure/conic_check.py

    Four independent coefficient identities and all four equal-sum checks passed.
