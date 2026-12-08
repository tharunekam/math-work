# Eight chords on the three-phase five-pin host: finite normalized incidence locus

In the direct five-circle terminal cover, the only eight-chord host with three free angles is similar to {p,p⁻¹,q,q⁻¹,r} on the unit circle. On its exactly-eight-chord stratum, every normalized board of at least seventeen points with at most one rare distance has algebraic coordinates. Consequently the putative boards for each fixed cardinality form a finite normalized semialgebraic set. This conclusion does not give the population at its isolated points.

The only global reductions used are the existing five-collinear and six-concyclic results: a remaining board has at most four points on a line and exactly five on this circle. There are therefore at least eight sites off the circle and off the real axis. Reflection in the real axis gives each such site one of two orientations. At least four distinct normalized records are necessary.

## Four-anchor projection

The eight distance labels are h(m)=2−m−m⁻¹ for the characters p², q², pq, p/q, r/p, rp, r/q and rq. Let the observer's squared spokes to p,p⁻¹,q,q⁻¹ be A,B,C,D respectively. Orient by A<B, reflecting the observer if needed and permitting either fifth pin r or r⁻¹. On the open half-plane the two spokes of each reflected pin pair differ. There are exactly (8 choose 2)·8·7=1,568 oriented records.

Put I=p−p⁻¹, J=q−q⁻¹, P=p+p⁻¹, Q=q+q⁻¹, L=Q−P, δ=A−B, τ=A+B−C−D, S=A+B. The observer in split complex coordinates (x,y) satisfies x−y=δ/I and x+y=τ/L. Both denominators are nonzero on this stratum, and these equations specify a unique oriented observer. The required polynomials are

    I(C−D)−Jδ = 0,
    (2S−4)L²I²−τ²I²+δ²L²+2PτLI² = 0,
    (2h−S)LI−(P−r−r⁻¹)τI ± (r−r⁻¹)δL = 0 for some h and sign.

The off-circle guard is (S−4)L+Pτ≠0. The source five-circular-eight-three-observers.js expands these exact Laurent polynomials.

Suppose p is transcendental. Work over the rational function field in p. Clear Laurent monomials and divide out factors forbidden by zero or equal chord labels before eliminating r. Such divisors are cyclotomic binomials obtained from the characters and their pairwise sums and differences. The first two equations yield a polynomial H in q over Q(p), by taking their r-resultant or a scalar equation when appropriate. Forbidden base characters are removed exactly. If the resultant is identically zero and the first equation is linear in r with its generic root on the old circle, admissibility forces both coefficients of that linear equation to vanish. This is checked by resultants and the coefficient gcd. A nonzero constant in Q(p) eliminates the whole record.

For a remaining H, specialization to p=37 modulo 65521 preserves its q-degree. A positive-degree divisor of the primitive H cannot lose degree at this specialization: divisibility over Q(p)[q] gives integral primitive factors by Gauss's lemma, and the product's leading coefficient remains nonzero. For each allowed fifth equation, intersect the specialized H with both resulting r-eliminants, or the scalar condition when appropriate. Their common polynomial is an upper bound on the reduction of every true q factor. A zero resultant gives no extra restriction. The per-record union is taken by lcm.

The second projection pass divides H in Z[p,q] by candidate factors Φ_n(p^a q^b), with coprime a,b and b>0, allowing a monomial unit. Each removed factor is confirmed by exact polynomial division. Its class is retained conservatively whenever its specialization shares a factor with the modular upper bound. The remainder is tested against that same bound. Every one of the 1,568 rows has empty modular remainder and zero uncontrolled branches. Thus the listed exact characters collectively contain every generic-p possibility. Searching the explicit bounded character bank suffices because the exact residual gcd is a unit; the search bound itself is not an assumption. There are 44 distinct resulting character conditions. Exactly 35 support the four records necessary for a board. Distinct character polynomials here define distinct irreducible curves, since (a,b) is primitive and Φ_n is irreducible under the associated integral change of torus basis. In particular an unknown positive-degree factor cannot be counted on two different curves.

## Reconstructing the fifth phase over each remaining curve

For each condition write p^a q^b=ξ with ξ a primitive n-th root. Choose integers U,V with aU+bV=1 and parametrize

    p=t^b ξ^U,     q=t^(−a) ξ^V.

Here t is transcendental, and the parametrization covers the torus curve (choose t=p^V q^(−U)). Arithmetic is in the fraction field of Z[ξ][t,t⁻¹], with exact cyclotomic reduction. Substitute into the original four-anchor, fifth-spoke, open-circle and chord-discrimination equations. Among their r-polynomials remove forbidden factors by fraction-free Euclidean division in this coefficient field. Laurent monomial units are cleared after arithmetic. To certify that a permitted root cannot occur, specialize t=37 and ξ to a primitive n-th root modulo 65521, retaining the degree of the saturated seed in r. Gcd against the required equations and each allowed fifth spoke gives an empty modular mask for every one of the 490 character–word pairs in the 35 necessary host curves. The integral divisibility justification is the same as above, or follows by extending the valuation at the chosen degree-preserving specialization for the monic seed. The degree-preserving seed ensures its roots do not escape to infinity. One primitive embedding suffices since the entire calculation before specialization was over the cyclotomic field; its conjugate characters have the same emptiness conclusion. No root-multiplicity or real-box approximation enters this step.

It follows that p is algebraic. Interchanging the two reflected pin pairs gives the same conclusion for q. The independent moving-pin rigidity theorem forces r to be algebraic over the four-pin coordinate field. Every other site has specified algebraic squared distances to three noncollinear algebraic pins, so subtracting their equations gives algebraic coordinates. For fixed cardinality, the labeled normalized incidence conditions are a finite Boolean combination of polynomial equalities and inequalities over the rationals. An infinite semialgebraic set has a nonconstant coordinate projection containing an interval; that would furnish a transcendental coordinate. Hence the normalized set is finite.

## Reproduction

The first pass and character lift are in five-circular-rank-three-projection.js and five-circular-eight-three-character-projection.js. The latter command on record ID i reproduces the ith exact character row. All 28 data shards are under five-circular-eight-three-characters/. The second pass is five-circular-eight-three-character-fibers.js and the stand-alone driver is five-circular-eight-three-curve-census.js. Executing the driver reproduces curve-fibers.json. The independent vertical-fiber argument is in five-circular-moving-pin-rigidity.md. These are ordinary exact arithmetic results; a native Lean verification of the entire finite incidence classification is still outstanding.