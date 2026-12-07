# Sparse regular-circle marks and nonperiodic rotations

Let A be an arbitrary finite planar set of n≥j≥5 distinct points, with j marked points B on a circle. Scale the circle to the unit circle. Write R for the number of positive distances occurring on at most n unordered pairs of A, D for all distinct distances of A, and ℓ for all distinct positive distances of B. The center can be present.

## Exact test on odd regular polygons

For B in an odd regular polygon there is an integer g≥1 such that

- ℓ ≤ R+(g−1)(4g+1).
- j²g ≤ (D+1)(2j+8(g−1)).
- D < R+floor(n/2).

The source in this directory constructs an actual transversal of the occupied dihedral classes, matches every excluded old length to a bank, and transports the result to the upstream rareDistances operator. For a desired bound R≥r+1, let t be the least positive integer such that ℓ≤r+(t−1)(4t+1). When j≥4 the Cauchy quotient is increasing in g. It follows that R≥r+1 whenever

(floor(n/2)+r)(2j+8(t−1)) < j²t.

For r=1 this gives a last admissible population 2ceil(j²t/(2j+8(t−1)))−3. For a general odd polygon ℓ≥ceil((j−1)/2). For instance, any 23 marks imply two rare distances through n=49. The earlier bound without multiplicative chord uniqueness reached n=37 in this example.

## Angular difference sets

Index B by U⊂Z/qZ. Then 2ℓ+1=|U−U|, since complex unit arguments give the same positive unoriented chord exactly when their differences are equal up to sign. If q is an odd prime, Cauchy–Davenport gives 2ℓ+1≥min(q,2j−1). In particular q≥2j−1 gives ℓ≥j−1. For j=101, q≥201 and n≤503 this gives two rare distances. For j=1009, q≥2017 the endpoint is 16127. The same numbers apply to any odd grid whenever the actual mark set realizes 100 or 1008 old chords respectively.

For a composite polygon first use the minimal rotational coset containing U, of order q′. Let H stabilize U−U in that cyclic group. If H is the whole group then |U−U|=q′. Otherwise U meets t≥2 cosets of H by minimality. Kneser's theorem gives |U−U|≥(2t−1)|H|≥(2−1/t)j≥3j/2. In particular |U−U|≥min(q′,3j/2). This is a statement about the minimal rotational order and is valid even when the initial polygon was presented with redundant order. A union of two full cosets whose three signed cosets are different attains the sparse 3/2 bound. The implementation independently enumerated all 2,796,190 nonempty subsets for odd q=3,5,…,21, checking these inequalities by integer cyclic shifts and bit counts.

The Kneser and Cauchy–Davenport results used here are classical. See [Hou, Leung and Xiang, J. Number Theory 2002](https://www.sciencedirect.com/science/article/pii/S0022314X02927939) and [Mathlib's Cauchy–Davenport declarations](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/CauchyDavenport.html).

## Transcendental rotations and the exceptional algebraic parameters

Fix j distinct integers E and a unit complex number z transcendental over Q. Points of the form z^e for e∈E need not be consecutive and need not belong to any finite polygon. After rotating and scaling, they can be the marked sites B. Let Δ(E) count distinct positive differences of exponents. Then ℓ=Δ(E)≥j−1 (differences with the smallest exponent are distinct and positive). The same exact test as above holds, with ℓ=Δ(E). In particular, any 101 distinct powers yield two rare distances through n=503, and any 1009 through n=16127. This includes placements translated or scaled by arbitrary real or complex parameters because the inverse similarity preserves distance multiplicities.

Here is a direct proof by specialization, with arbitrary positions for the other n−j sites. Fix E,n,r and suppose the displayed integer test holds with ℓ=Δ(E). Parametrize z by z(s)=(1−s²+2is)/(1+s²) for real s; this omits only −1. Enumerate the remaining n−j points by independent real coordinates. Pairwise distinctness is polynomial after clearing positive denominators. For each partition of the finite set of unordered pairs, its exact distance-equality pattern is expressed by polynomial equalities of squared distances within each part and inequalities between different parts. Whether R≤r is a test on the block sizes. The finite union of these allowed patterns, existentially projecting away the other coordinates, is a semialgebraic subset of the real parameter line defined over Q by quantifier elimination for real closed fields. Negative exponents cause no poles because |z|=1.

Primitive roots of odd prime order tending to infinity are dense on the circle. For primes exceeding twice the span of E, all exponents are distinct modulo the prime, and two unsigned differences give the same chord exactly when the integer differences agree. Hence every such admissible root has exactly Δ(E) old labels and satisfies the odd-polygon conclusion for every completion. Its parameter is absent from the exceptional semialgebraic set. No interval can remain, so the exception set is finite. Each point is real algebraic, as a finite semialgebraic set defined over Q is contained in the union of the real zero sets of finitely many nonzero rational polynomials in one variable. Thus every transcendental z satisfies the theorem. For each fixed E,n,r only finitely many algebraic unit multipliers can violate it. The proof does not assert that any exceptional angle exists.

For this projection and univariate decomposition see [Basu, Pollack and Roy, Algorithms in Real Algebraic Geometry, Chapters 2–3](https://www.cs.umd.edu/~gasarch/COURSES/752/S26/slides/AlgorithmsInRealAlgGeom.pdf). This proof uses exact distance-pattern preservation and projection, so it does not require extension points of special configurations to vary continuously with z.

## Direct geometric proof and higher-rank parameters

For any finite set of algebraically independent unit parameters over an odd cyclotomic field, sending them to their squares and the odd roots to their squares induces an isomorphism from the generated rational function field onto its squared-parameter image. The source is algebraic over that image, so a common complementary transcendence basis extends the isomorphism to rational function fields whose algebraic closures are both C. Extension to the algebraic closures gives a field automorphism σ of C. Thus every member of the multiplicative group Γ generated by those parameters and odd roots satisfies σ(x)=x². No continuity or commutation with conjugation is needed for arbitrary observer coefficients.

Take any such group of unit complex numbers. There is no element of order two (σ fixes −1) and no unit chord of length 1 (it would produce a primitive sixth root and hence −1 in the group). All rank-one and multiplicatively independent higher-rank cases in this class enjoy the same finite bank estimate as an odd polygon. To see this without any implicit finiteness assumption on Γ, choose one realizing offset for each of the finitely many old labels in each offending bank. The resulting finite set of offsets satisfies the quartic identity, and therefore has at most four members. In a single rotation coset multiplicative chord uniqueness still leaves at most one positive old label. The row comparison for unequal-radius observers is the two-diamond elimination applied to each chosen finite set of ordered pairs of actual marked sites after applying σ to all coefficients. Equal-radius observers sharing a spoke belong to the same Γ-dihedral class, by two-circle intersection and closure under products and inverses. The finite representative calculation and all subsequent inequalities are identical. PowerCircle.lean supplies the finite eight-pair and four-offset physical kernels with explicit power action and arbitrary complex observers.

If Γ is torsion-free then every finite subset B satisfies |B/B|≥2j−1 in its finitely generated ordered abelian span, hence ℓ≥j−1. Pure torsion-free higher-rank examples therefore share the 503 and 16127 endpoints. For mixed odd torsion and free parameters retain the actual difference multiplicity ℓ.

## Verification status

A separate exact computation used integer Laurent polynomials in a transcendental unit t, with conjugation t↦t⁻¹. Across 160 actual configurations, 126,870 unordered pairs, 8,800 representative-row comparisons and 20,160 bank comparisons, every asserted bound held. There were 4,742 observed old-label hits. No numerical approximation to an angle or field coefficient enters this replay.

The integer group replay and threshold computations were executed independently. The ordinary semialgebraic specialization proof is separate from the source for the prime-grid and field-endomorphism geometric lemmas. The exceptional-set projection theorem and existence of the field automorphism have not been graded here in Lean. The required stock job must verify each submitted Lean module before any kernel claim. These are conditional geometric cases of the unrestricted problem.
