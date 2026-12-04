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
