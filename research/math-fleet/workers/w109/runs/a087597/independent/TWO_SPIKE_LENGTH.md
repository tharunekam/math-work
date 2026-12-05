# The leading input plateau for widely separated output spikes

Let D and T be the decimal adjacent-absolute-difference map and the triangular-number function. Write L for the number of decimal digits of an input T(n) satisfying

    D(T(n))=T(2(10^r+10^s)),    0≤r<s.

Along any infinite sequence of distinct exponent pairs with associated inputs, one necessarily has

    r→∞,    s/r→∞,    L−2s→∞,    (L−2s)/s→0.

The [bounded-ratio and fixed-lower-spike theorem](https://github.com/tharunekam/math-work/blob/f91435d53c56f40d7f2485cdd8b577df29eca370/research/math-fleet/workers/w109/runs/a087597/independent/TWO_SPIKE_FINITE.md) gives the first two limits. The length inequality L≥2s+2 follows from the output's top digit. The remaining conclusions constrain the leading plateau in a hypothetical family; they do not establish whether such a family exists.

## A large relative plateau

Fix ε>0. Suppose L≥(2+ε)s on infinitely many distinct exponent pairs. We have r=o(s), and in particular s>2r at all sufficiently large pairs. Put x=10^r, y=10^s, z=10^floor(L/2), t=3(2n+1). Fix the leading digit a, units digit u, signs of the five transitions and parity of L by subsequences. As in the preceding work,

    t² = H z² + B(x,y),    H=8a·10^(L mod 2),
    B(x,y)=9−8u + 80(±x ± y ±2x² ±4xy ±2y²).

The W53 growth estimate gives L=O(s). Since B(x,y)=O(10^(2s)), the absolute value of B/(Hz²) is O(10^(−εs)). At the ordinary real place expand the positive root t=√H z (1+B/(Hz²))^(1/2). For each fixed N, truncating before the Nth power of B/(Hz²) gives a Laurent polynomial W_N(x,y,z) and an error ≤C_N10^((C−Nε)s), where C is fixed independent of N.

Use the coordinates t and the distinct Laurent monomials of W_N together with 1, listing 1 once. All the monomial values are rational {2,5}-units. At 2 and 5 use coordinate linear forms. At infinity replace the t form by t−W_N and keep the monomial forms. Each local family is independent. Before normalization, the product of the absolute values of these forms over the three places is bounded by the real truncation error, since |t|₂, |t|₅≤1. Clear denominators and normalize the tuple to a primitive integer vector with a common {2,5}-unit; the product of forms is invariant. This normalization is possible because the tuple contains 1 and the only denominators come from powers of 2 and 5. Its height is at most 10^(C_N' s). Choose N with Nε>C. Schlickewei's Subspace Theorem now puts the resulting vectors in finitely many proper rational subspaces.

A relation omitting t supplies a nonzero Laurent relation in x,y,z. If it contains t, solve for t and square. The result is again a nonzero Laurent relation: over ℚ(x,y), a Laurent square in z cannot equal H z²+B(x,y), because its nonzero constant and leading terms would force a degree-one root with both coefficients nonzero, producing a nonzero linear term. A fixed nonzero Laurent polynomial at powers of ten confines the largest two exponent weights to bounded integer difference, hence the solution triples (r,s,floor(L/2)) to finitely many rational affine planes, as in the [two-spike confinement proof](https://github.com/tharunekam/math-work/blob/cf9314e3c4801f58df530e97f6dcdee83dd58870/research/math-fleet/workers/w109/runs/a087597/independent/TWO_SPIKE_SLOPES.md).

A plane omitting the length gives an affine line in (r,s), incompatible with both r→∞ and s/r→∞. On a remaining plane c floor(L/2)=αr+βs+d with c>0, the relative plateau and r=o(s) give β/c≥1+ε/2. Fix residue classes of r,s modulo c and substitute two new base-10 variables U,V as in the confinement proof. Reapply the same real expansion and the Subspace Theorem after grouping distinct Laurent monomials; all height and truncation estimates still hold, even if some monomials become constant after substitution. A nonzero Laurent relation in U,V again gives affine lines. In the only remaining case, rescaling U,V by 10^(r₀/c), 10^(s₀/c) gives the Laurent square identity

    F(Z,W)² = B(Z^c,W^c) + γ Z^(2α)W^(2β)

over a real number field, with γ positive algebraic. Choose positive integers i<j with j/i large so that 2αi+2βj>2cj and j/i≠2. Substitute Z=T^i,W=T^j. The head strictly exceeds the top packet degree D₀=2cj. The specialization is impossible by the coefficient argument in the confinement proof: the constant root is ±1 or ±3, the root coefficients through half the head degree are all in 5ℤ_(5), and both the top packet at 2cj and the intermediate packet at c(i+j) have valuation exactly one. If the half degree is at least D₀, descending through the missing upper coefficients contradicts the intermediate packet instead. Thus no infinite sequence with a fixed positive relative plateau exists.

## A fixed plateau

Suppose w=L−2s is fixed on infinitely many distinct pairs, so w≥2. Combine the top packet and the input head to obtain

    t² = H₀ y² + G(x,y),    H₀=8a10^w±160,
    G(x,y)=9−8u+80(±x±y±2x²±4xy).

Here H₀>0 and v₅(H₀)=1. Because r=o(s), the real absolute value of G/(H₀y²) is O(10^(r−s)) for large s. Truncate t=√H₀ y (1+G/(H₀y²))^(1/2) and apply the same real-place argument, now directly in x and y. Any nonzero Laurent relation confines r,s to finitely many rational affine lines, which again contradicts r→∞ and s/r→∞. A Laurent square identity over ℚ would have y²-leading coefficient H₀, so in ℚ(x) the square of the leading coefficient of the root would equal H₀. A rational function with constant nonzero square is itself rational constant; the odd 5-adic valuation of H₀ rules this out. This excludes each fixed w. Together with the positive relative-plateau exclusion and the lower bound w≥2, it proves the two length limits.
