# How a signed-triple occupancy cap controls vertices and ordinary sumsets

Suppose a hereditary class of nonnegative integer rows has O(N^(1/3)) vertices in every integer interval of length N≥1 with a uniform implied constant. Suppose that, along every sequence of growing physical scales R and possibly varying rows, each vague limit μ of the rescaled counting measures R^(−1/3)Σ_(a∈A)δ_(a/R) obeys

    μ*μ*μ̃ ≤ κ dx,    μ̃(E)=μ(−E),

as locally finite measures, for a fixed finite κ>0. It suffices that this assertion hold after restricting the vertices to arbitrary bounded physical windows, with the same κ; exhaustion then gives the needed finite-shell versions. For η=κ/2 the consequences below have exactly the indicated scaling factors.

* At individual endpoints, limsup |3A∩[0,N]|/N ≤ 0.280123409 η and limsup |2A∩[0,N]|/N^(2/3) ≤ 0.821490 η^(2/3).
* On long moving physical log windows the corresponding normalized mean bounds are strictly smaller than 0.117743639011 η and 0.408920806933 η^(2/3), respectively. In particular the first number bounds the upper logarithmic Banach density of the distinct triple labels.
* The upper moving physical mean of A(t)/t^(1/3) is strictly smaller than (η/C₁)^(1/3), where C₁=1.55018657930360… . Uniformly on long moving rank windows, the power mean of order −1/3 of a_i/i³ therefore exceeds C₁/η by a positive amount.
* The vertex endpoint bound is limsup A(N)³/N ≤ κ/0.574636066. This uses White's published lower bound on the least L² squared norm of the autoconvolution of a probability density on a unit interval.

## Scaling a general cap

Put μ'=η^(−1/3)μ. Its signed cap is now two. For a shell restriction and nonnegative pair weight satisfying W(a,b)²≤(H(a)+H(b))/2, the sum image ω of W dμ'² satisfies

    ‖ω‖₂² ≤ 2∫H dμ'.

To see this, smooth the pair difference against the autocorrelation of a compactly supported smooth nonnegative probability density tending to δ₀. In the integral with four vertex slots the product W(a,b)W(c,e) is at most the average of the four H values. Condition on each chosen slot in turn. The smoothed signed triple measure from the three remaining slots has value at most 2 for every fixed center, by the measure domination hypothesis, including when the fixed vertex law is singular. Integrate the H weight, then use weak compactness in L² as the smoothing width tends to zero. This argument also applies to the signed and reflected pair measures.

All single-endpoint analytic steps in [EndpointTripleMomentBound.md](EndpointTripleMomentBound.md) and [PairSumEndpointAndGridVariance.md](PairSumEndpointAndGridVariance.md) now apply to μ'. The h-fold convolution of μ has η^(h/3) times the mass of the corresponding convolution of μ'. The number of actual distinct labels is at most the ordered count divided by h! up to O(n^(h−1)) at height O(R), n=O(R^(1/3)), even when different unordered multisets represent the same label. Indeed repeated-index tuples account for the error, while every label represented by a distinct-vertex tuple has at least h! ordered representations. This proves the endpoint transfers.

Similarly log-sampled tangent laws are invariant under normalized dilations, and scalar scaling commutes with these dilations. The arguments in [PhysicalLogOccupationBound.md](PhysicalLogOccupationBound.md) and [LogarithmicPairTripleDensity.md](LogarithmicPairTripleDensity.md) use the signed cap, the pair norm just proved, the uniform interval bound and dilation stationarity. They give the moving physical and rank claims above. For the inverse rank moment one uses a_i≥c i³ from the uniform interval count beyond the initial ranks, and transfers Σ a_i^(−1/3) by clipping the extreme price tail as in the cited proof. All strict improvements here are uniform over varying rows in the given class.

Finally let m be the mass of μ on a scaled unit endpoint interval. The pair convolution of λ=μ/m is in L² with squared norm ≤κ/m³. The inequality of E. P. White gives ‖λ*λ‖₂²≥0.574636066. Its stated density version also applies to probability measures: mollify λ by a smooth density supported on [0,ε], rescale support length 1+ε to one, and use L² convergence of the mollified pair convolution. Thus m³≤κ/0.574636066. White already gives the κ=2 ordinary B₃ specialization. See [White, Canadian Mathematical Bulletin 67 (2024), 108–121, Theorem 1.1 and Corollary 1.2](https://doi.org/10.4153/S0008439523000565).

## Six-distinct weak rows

The finite signed-row reduction in [the finite weak signed-row theorem](https://github.com/tharunekam/math-work/blob/6e82a2e643262dac06468dc6bcca1d8a90f889ce/research/lefttosolve/Erdos41.erdos_41/WeakThreeGenericSignedRows.md) gives κ=6 for the physical tangents of the original six-distinct B₃* rows. Consequently

    limsup A(N)³/N ≤ 10.441392,
    limsup |3A∩[0,N]|/N ≤ 0.840370227,
    upper logarithmic Banach density of 3A < 0.353230917033,
    uniform moving lower cubic price power-mean of order −1/3 > 0.5167288597678.

The finite extremum comparison historically given in Timmons, Theorem 1.6 is (162N)^(1/3) for B₃*; his (18N)^(1/3) in Theorem 1.5 is for the more restrictive B₃⁺ condition. Here B₃* forbids equal triples with all six entries pairwise distinct. [Timmons, Integers 14 (2014), A1](https://math.colgate.edu/~integers/o1/o1.pdf).

## Explicit finite weak bounds

More generally suppose that, after deleting at most Bn² ordered signed triples in an n-point row, every integer site is represented by at most κ remaining signed triples. Fix the fourth vertex in the pair autocorrelation. At each displacement the undeleted rows contribute at most κn, and the deleted rows contribute at most Bn³ over all displacements combined. With the positive periodized smoothing kernel of [FiniteEndpointTripleSmoothing.md](FiniteEndpointTripleSmoothing.md), whose supremum is 2/(3h), the energy bound is κn(1+2Bn²/(3κh)). The endpoint counting and vertex arguments therefore give for integer h≥1

    n³ ≤ (κ/0.574636066)(N+h)(1+2Bn²/(3κh)),
    |3A∩[0,N]| ≤ (κ/2)·0.280123409 (N+3h)(1+2Bn²/(3κh)) + n²/2+n/3.

In the second bound, the counting correction remains an upper bound when multiple unordered triples share a label. The same proof gives |2A∩[0,N]| ≤ (κ/2)^(2/3)·0.821490 [(N+2h)(1+2Bn²/(3κh))]^(2/3)+n/2.

For six-distinct B₃* the cited finite reduction allows B=1603, including triples with a repeated entry. It follows, for instance, that every N≥2⁹⁰ satisfies

    n³ < (21/2)N,           |3A∩[0,N]| < 0.846 N.

Indeed n³−Bn²≤κ(3N+1), so n≤4N^(1/3) for N≥2⁹⁰, since 4N^(1/3)>B and 64N−16BN^(2/3)>18N+6. Choose h to be the ceiling of the minimizer of the corresponding two positive error terms. The vertex product is at most (√N+√(B/9)n)²+1, and the triple product is at most (√N+√(B/3)n)²+3. Here √(B/9)<14, √(B/3)<24 and n/√N≤4/32768. The exact comparisons are in the accompanying receipt. This gives error O(N^(−1/6)) in the endpoint coefficients, with absolute constants, even for changing weak sets.

The analytic implication from κ and the combinatorial verification of the cap for a particular class are separate steps; the latter uses the finite classification in the cited signed-row proof.
