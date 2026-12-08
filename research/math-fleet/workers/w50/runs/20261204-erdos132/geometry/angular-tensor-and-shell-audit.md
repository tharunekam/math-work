# Independent audit of the angular-order and rational-shell reductions

The 6,736 weighted cyclotomic traces were recomputed in an independent rank-192 tensor basis. The ten possible angular orders, the seven constant weighted-trace orders, and every one of the 22 translated pairs of nonconstant orders agree with the earlier power-basis calculation. A separate rational solve recovers all four geometric radius rows from 45 systems. Neither stage uses the original polynomial division routine, fundamental-discriminant Gauss sums, or SymPy.

## The short-relation degree argument

Consider an indexed irreducible relation over a multiquadratic field K, of at most five terms. After normalization let m be the order of the generated root group. If p^a exactly divides m for odd p and a≥2, the cyclic layer over Q(ζ_{m/p}) has degree p. Its intersection with the multiquadratic extension has degree dividing a power of two, so adjoining K leaves this degree p unchanged. For p=2 and a≥4, every quadratic character in K has conductor with 2-part at most 8. A cyclotomic container for K and ζ_{m/2} has 2-part exactly 2^(a−1); the next layer still has degree two. In either situation group by powers modulo p. If all grouped coefficients vanish, each group is a subrelation; irreducibility forces just one nonempty group, contradicting the definition of m because the normalized relation includes 1. Otherwise the p independent powers contradict a nonzero group. This proves the odd part squarefree and the 2-part at most 8.

For odd p dividing the remaining m, the group over Q(ζ_{m/p}) is cyclic of order p−1. Its intersection with the multiquadratic extension over that base has group both cyclic and of exponent two, hence a quotient of order at most two. The coefficient polynomial in the primitive pth root is nonzero by the same irreducibility argument and has at most five nonzero entries. It vanishes at at least (p−1)/2 distinct pth roots. Tao's prime Fourier uncertainty inequality applies to its complex coefficient vector: t nonzero coefficients allow at most t−1 vanished Fourier entries. Thus p≤9. This proves m divides 8·3·5·7=840. See [Tao, An uncertainty principle for cyclic groups of prime order](https://arxiv.org/abs/math/0308286).

In the five-term comparison with a nonzero rational translation, a minimal block containing the constant puts at least one direction in μ840. Its inverse lies there as well. If the other direction were outside μ840, its two entries must form an independent vanishing block in their coset. Their equal nonzero coefficients give zero trace, hence order four, a contradiction. With zero translation and unequal products of radii, the rational relation for the squared directions has a nonzero constant. Its five-term irreducible blocks have root ratios in μ30 by Mann's theorem. Either the two traces of the squared directions are rational, or both original directions are in μ60, as in two-angular-frames.md. The independent computation below removes this latter nonrational possibility entirely.

## Integer tensor basis and rational affine lines

Use B=Q(ζ8)⊗Q(ζ3)⊗Q(ζ5)⊗Q(ζ7). Coprime conductors and φ(840)=4·2·4·6=192 show the multiplication map identifies B with Q(ζ840). The product of the four chosen primitive roots is itself a primitive 840th root. On the 8th-root factor reduce by ζ8^4=−1. On a prime-order factor reduce the highest power by the sum of the lower powers with a minus sign. No degree-192 cyclotomic polynomial is computed.

Let i=ζ8². Use ζ8+ζ8⁻¹, −i(ζ3−ζ3⁻¹), 1+2(ζ5+ζ5⁻¹) and −i(ζ7+ζ7²+ζ7⁴−ζ7³−ζ7⁵−ζ7⁶) for the positive square roots of 2,3,5,7. Positivity follows for the usual complex embedding (for seven, the positive quadratic Gauss sum identity, or simply the sign of sin(2π/7)+sin(4π/7)−sin(π/7)). The checker separately squares every vector and demands the exact integer. Products give all 16 radicals. Each computed coordinate of a product times a trace has absolute value at most 240 by the absolute coefficient sums of these elementary expressions. Consequently the integer additions used in forming coordinates are exact even before the safe-integer checks; the ratio and quadratic arithmetic use exact reduced integers and BigInt.

Remove the rational coordinate of each weighted trace and divide all remaining integer coordinates by their positive gcd, retaining orientation. A nonzero rational translation between two positively rescaled traces requires matching normalized vectors and unequal normalized constant terms; conversely these tests detect the algebraic affine relation before geometric realizability. The independent comparison matches the original 22 unordered pairs exactly. For zero translation with unequal products h,j, the equation requires T(u)² and T(v)² to have distinct positive rational scale, since their ratio is j/h. For all 31 unsigned μ60 angles the checker computes T(u)²=T(u²)+2 and groups the full nonconstant vectors by their primitive integer line. No group contains unequal scales. Therefore every such actual zero-translation coincidence has both trace squares rational, with the vanishing traces included.

## The four external unit-chord rows

In the nondegenerate unit-host comparison both original directions are now in μ24∪μ10. A nonrational host trace has only five possible orders, namely 5,8,10,12,24. Use a Galois automorphism to fix a primitive exponent for the host; it preserves these angular subgroups and rational radii. The squared comparison direction is in μ12∪μ5, giving nine unsigned choices. Thus 45 exact systems suffice for a second derivation of all four rows, independent of the previous 1,531-order search.

Let X=T(v), Y=2+T(w), where w is the squared comparison direction, A=k+l−2, h=kl. For every coordinate i>0 the equation (X+A)²=hY gives the linear constraint 2X_i A−Y_i h=−(X²)_i. Two independent rows determine A,h by Cramer's rule. In rank one solve the first row for one variable and substitute in the scalar-coordinate quadratic. Verify all 192 original coordinates and retain positive rational roots of t²−(A+2)t+h, excluding {1,1}. With the canonical host, the results are

| Host order | Squared observer direction | Squared radius pair |
|---|---|---|
| 10 | 1 | {1/4,5/4} |
| 12 | 1 | {1/2,3/2} |
| 12 | Same primitive direction as the host, up to inverse | {1,2} |
| 12 | Same primitive direction as the host, up to inverse | {2,3} |

Run `node check-angular-tensor.mjs` in this directory. It checks exact equality against the two published JSON files before printing its own result. The recorded output is an independent exact arithmetic replay, without a new Lean certificate.
