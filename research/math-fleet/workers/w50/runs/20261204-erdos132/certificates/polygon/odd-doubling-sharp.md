# Odd-order doubling caps and an infinite sharp family

This is an independent audit of the W50 root worker's odd-order cyclotomic doubling argument. It substantially strengthens the 11/12 Beukers–Smyth corollary for odd axial rows.

Let q be odd, ζ a primitive qth root of unity, and K=Q(ζ). The automorphism σ:ζ↦ζ² exists also for composite odd q. Every trace X=x+x⁻¹ of x∈μ_q satisfies σ(X)=X²−2. In particular, work with underlying μ_q traces for signed axial points: a negative axial sign belongs in an affine coefficient. Simply applying the displayed doubling formula to the negative coset's signed trace would be wrong.

Suppose that three distinct such X map to μ_q traces Y by Y=αX+β, with α≠0. Two distinct matches first show α,β∈K. Every match is a root of

    (α²−σα)X² + 2αβX + β²−2+2σα−σβ = 0.

Three roots force the polynomial to vanish identically. The middle coefficient gives β=0, the constant gives σα=1, and injectivity gives α=1. Thus any different nonconstant signed affine grid intersects the old trace grid in at most two distinct values, and the same argument compares two signed axial spectra after renormalizing. Constant rows need their own one-label case.

For an arbitrary noncentral observer p off the unit circle, let C=1−|p|², u=conj(p), v=p. Each old-matching spoke from x∈μ_q gives an old trace Y=C+ux+v/x. Three distinct x recover all three coefficients in K, because after multiplication by x this is ordinary degree-two interpolation with invertible Vandermonde matrix. There is no assumption that the original observer is algebraic. For all matches the fourth-degree polynomial

    (u²−σu)x⁴ + 2Cux³ + (C²+2uv−2−σC)x² + 2Cvx + v²−σv

vanishes. The cubic coefficient 2Cu is nonzero. Thus at most four actual core sites give an old-matching spoke. A noncore observer on the unit circle gives zero such spokes by the endpoint/inverse criterion. The center gives zero because the old chord of length one requires a sixth root, unavailable for odd q.

For every odd q divisible by three and at least nine, the bounds of two distinct old values and four actual spokes are attained by the following single axial observer. Put θ=2π/q, X=2cos θ, Z=2cos(θ−2π/3), and t=X+Z=2cos(θ−π/3)∈(1,2). The identity X²+XZ+Z²=3 gives

    1−t²+tX = X²−2,      1−t²+tZ = Z²−2.

The right sides are the doubled-angle old traces. Both are positive-chord labels (the underlying twice-exponents are nonzero). Their two chord lengths are different: X and Z are distinct and an odd root grid has no opposite traces. The four distinct vertices of phases ±θ and ±(θ−2π/3) prove sharpness. At q=9 this observer is 2cos(π/9), and at q=15 it is the golden ratio. The exact ring replay verifies both examples as polynomial identities in Z[ζ] with their correct cyclotomic relations, as well as every core vertex in those examples.
