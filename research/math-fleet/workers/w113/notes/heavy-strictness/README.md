# Strict sparse halves on the complete original W110 pentagon-heavy numerical route

On every original W110 heavy cone whose positive support is one of the 120 supports not homomorphic to the eight-vertex Andrásfai graph F₃, some original half has unordered energy strictly below 1/50. Every one of the four registered Lean sources was read from the immutable source fork at ef410961f6459cfd6e96d432b01d75a29b86fe0a. The proof below works directly with their published mixtures and routing definitions, including their actual choices between affine and crown arguments. It also permits the weak closures of the numerical leaf inequalities.

The four source digests, the support census digest, the graph digest and the per-leaf results are recorded in verification.json. The charged support is the original thirteen physical vertices, with total mass one. The nineteen minimal forbidden supports have nine vertices each. Their upward closure consists of the 120 residual supports, as verified by checking all 8,192 masks.

## Original dispatch and identities

The original four tables assign 24 of 32 numerical cells to affine proofs. They contain 96 leaves and 925 physical linear selectors, 8,815 terms with a positive coefficient times a product of two nonnegative context forms, and 1,028 positively weighted squares. The other eight cells are 2, 3, 10, 16, 17, 18, 19 and 26. Their original crown duals yield w({3,5,8})≥11/50 and w({2,3,4,5,8})≥1/2. The latter set induces only edge 2–4. First use its three isolates and then allocate any residual to the endpoints. At most 7/25 mass goes into them, giving unordered energy at most 49/2500 by AM–GM. This also handles all these crown cells on their closed cones.

The independent verifier matches each signed split child to its original Lean context and checks that the final joins reach precisely the original root of each numerical cell. The initial rows are the 38 original heavy forms, then five bit-dependent outer forms. A strong root adds one extra gain form for each true bit. For a child sign the checker appends the selected form unless it matches an existing form after the initial 38 entries. This same row is then reused. Only nonnegativity is used in the independent computation.

For a physical selector matrix Aₖ with positive denominator Dₖ, selected half is Aₖw/Dₖ. The verifier decodes every original matrix from its nibble row tags and its explicit diagonal or signed bit-packed rows. It checks all 12,025 half-mass column identities. For each of the 9,721 diagonal rows it checks its bound directly. For the 2,304 remaining rows it decodes the two original Farkas witnesses from their variable-length integers and verifies each lower and upper capacity inequality in all thirteen coordinates. Hence every selector is feasible at every point of the closed leaf.

Let B be the ordinary symmetric adjacency matrix, and let T be total weight. The original positive integer mixture weights bₖ are read from its scale, numerator and Dₖ. For each leaf, directly form the integer quadratic polynomial

    Q(w) = ∑ₖ bₖ [Dₖ²T² − 25 (Aₖw)ᵀB(Aₖw)] − ∑ⱼ cⱼLⱼ(w)L′ⱼ(w) − ∑ₜ dₜMₜ(w)².

Here the displayed generator coefficients include the original scale and are strictly positive. The products use registered nonnegative forms; the center of each square is an unrestricted linear form. The verifier expands the 91 commutative monomials of Q, combining ordered off-diagonal contributions. Every one of the 8,736 coefficients is nonnegative; 4,459 are strictly positive. Thus the complete mixture margin is the sum of these nonnegative terms, the displayed products, and squares. When no selector is strictly sparse, the mixture margin is nonpositive. Consequently every positive generator and every positive coordinate monomial must vanish.

## Excluding equality

On each leaf the checker tests each of the nineteen required positive nine-vertex submasks, allowing all other vertices to have arbitrary nonnegative weights. A positive coefficient of wᵢwⱼ with both vertices mandatory immediately excludes equality. This resolves 931 of the 1,824 tests. For the other 893, the checker enforces zero for every positive square and each diagonal product. It uses fraction-free rational elimination to reduce every original context form modulo the current homogeneous equality span. A reduced form with nonnegative coefficients and a strictly positive coefficient at a mandatory vertex is positive. A nonpositive reduced row with a strictly negative coefficient at a mandatory vertex contradicts the required nonnegativity. A mandatory coordinate forced to zero is also a contradiction.

If one factor of a vanished product is positive, the other factor must vanish. If two undecided factors remain, branch on which vanishes. The search reports exclusion only when both sides close. It closes all 893 outstanding tests. Separately the verifier sets the omitted coordinates literally to zero for each of the 120 named supports and repeats the test; all 11,520 leaf/support combinations close. No equality classification for the entire unrestricted graph is assumed in these calculations.

The distinction between displayed products and the implicit coefficient residual matters. With the displayed products and squares alone, ten minimal-support tests survive, all at C20.N1. For its single physical policy the original bD² is 2,048. The diagonal residual coefficients are at least 26 and the combined off-diagonals at least 52, so Q(w)≥26T² on the entire cone. For T=1 the resulting half has unordered energy at most 1011/51200, a uniform gap of 13/51200 below 1/50. This stronger inequality holds regardless of the positive support.

## Reproduction

Use an existing checkout of the original source fork with commit ef410961f6459cfd6e96d432b01d75a29b86fe0a available. The W113 verifier reads its four proof blobs and independently checks their SHA256 values. It leaves both checkouts unchanged.

    node check_original_heavy.mjs --git /path/to/open-math-agents

The alternate invocation `--files /path/to/source-root` reads the same bytes from the four original paths below that root's proofs directory. The output is exactly verification.json. The original support census, the W113 exterior audit and the light numerical analysis are separate inputs and receipts.

[Original four-source fork](https://github.com/tharunekam/open-math-agents/tree/ef410961f6459cfd6e96d432b01d75a29b86fe0a) · [Original light equality elimination](https://github.com/tharunekam/math-work/commit/2553ab9e4ac38d1c245006234d376d1ea9b27c95) · [Strict exterior audit](https://github.com/tharunekam/math-work/commit/64e7cd92a887f273eda65c9cd2403ac73a7fe119).
