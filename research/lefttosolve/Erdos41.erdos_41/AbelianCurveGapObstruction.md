# Scaled four-site correlations on curves in abelian varieties

Let B/F_Q be an abelian variety of fixed dimension b with a symmetric very ample line bundle L defining a projective embedding over F_Q. Let C⊂B be a geometrically irreducible curve of L-degree at most Δ, and suppose A⊂C(F_Q) is an ordinary B₃ row of at least cQ sites for fixed c>0. Write D_A for its proper directed differences. For fixed coprime positive r,s whose ratio is not a power of the characteristic (allowing negative exponents), one has

    |{(z,w)∈D_A² : sz=rw}| = O_(Δ,b,r,s)(Q)

uniformly for sufficiently large Q. This complements the torus result in *ToricCurveGapObstruction.md*. Here multiplication by the characteristic need not be pure Frobenius on the ambient abelian variety; the proof isolates a different prime in the polarization degree.

## Polarized stabilizer calculation

Work first over an algebraic closure of characteristic p. Let X⊂B be irreducible of dimension d and let H be its reduced stabilizer, with identity component of dimension t. For every prime ℓ≠p,

    v_ℓ(deg_L([n]X)) = v_ℓ(deg_L X) + 2(d−t)v_ℓ(n) + O_H(1),

where the bounded error is uniform in n. Indeed, for the symmetric embedding one has [n]^*L≅L^(n²), so the total generic degree of [n]:X→[n]X times deg_L([n]X) equals n^(2d) deg_L X. The separable degree is the number of geometric n-torsion points stabilizing X: outside the finite union of proper intersections with nonstabilizing torsion translates, these are exactly the distinct points in a generic fibre. The remaining inseparable degree is a power of p, which does not affect v_ℓ. The ℓ-primary torsion inside H⁰ at exponent ℓ^j has size ℓ^(2tj), and the finite component group changes this by at most its own order. These give the formula. Symmetric pullback and the prime-to-characteristic torsion order are standard multiplication formulas. [Milne, *Abelian Varieties*](https://wstein.org/edu/Fall2003/252/references/milne-abvar/Milne-Abelian_Varieties.pdf) and [Snowden, Abelian varieties, lecture 4](https://websites.umich.edu/asnowden/teaching/2013/679/L04.html).

If [r]X and [s]X are translates, then so are [r^k]X and [s^k]X for every k. Translations preserve L-degree by numerical equivalence. For a prime ℓ≠p with distinct r,s valuations, comparing the preceding formula and taking k→∞ gives d=t. Hence X is a translate of its identity-component stabilizer. No assumption on how much p-torsion is étale is involved.

## The difference surface

Put X=C−C, an irreducible projective subvariety containing zero of dimension at most two. If it has dimension one then every C−y equals X, hence C is a coset of a curve subgroup. If X is a coset of dimension at most two then X itself is an abelian subvariety defined over F_Q, and all unordered triple sums of A lie in a translate of X(F_Q). The standard abelian Weil bound gives |X(F_Q)|≤(√Q+1)^4, contradicting binom(|A|+2,3) distinct triple sums at |A|≥cQ for sufficiently large Q. Alternatively its bounded projective degree gives O_Δ(Q²) directly by projective slicing. Thus X must be a non-coset surface.

Its L-degree is at most 2Δ². On the product S of two smooth models of C, let E be the pullback of L by (u,v)↦u−v. Let H be the sum of the classes of one horizontal and one vertical fibre. Then H²=2 and E·H=2deg_L C by invariance of numerical degree under translations and inversion. The Hodge index theorem gives E²≤(E·H)²/2≤2Δ². Since the image X is a surface, the map from S is generically finite and deg_L X≤E².

Now [s]X and [r]X are distinct surfaces by the stabilizer comparison. Their intersection has total component degree at most (2Δ²)² r^4 s^4 by Bézout, since deg_L([m]X)≤m^4 deg_L X. Each component is a curve or point. For a curve of projective degree δ, choose a nonconstant ratio of two coordinate forms on that component. Each rational projective value of this ratio cuts at most δ points; any simultaneous zeros of numerator and denominator contribute at most δ more. Hence the rational intersection count is at most (2Δ²)² r^4 s^4 (Q+2). Each common value permits at most (rs)^(2b) pairs of preimages in the ambient group. The announced bound follows. In particular ordinary B₃ subsets of fixed-complexity curves in cubic-sized abelian group models cannot exhibit a quadratic number of gap matches at a non-Frobenius rational scale.
