# The matching-band exchange on nearly equal row sums

Let F be an order-n zero-diagonal symmetric Toeplitz matrix with its band values f(1),…,f(n−1) a permutation of 1,…,n−1. Suppose along a sequence tending to infinity that

    max_i |Σ_j F_ij−n²/2| = o(n^(3/2)).                               (1)

For any adjacent inversion Δ=f(d)−f(d+1)>0 with 2d≥n, let G sort the two band values. Then

    liminf n²/(4Δ) · log[per(F)/per(G)] ≥ 1−1/√2 > 0.                 (2)

The d and Δ may vary arbitrarily with n. This includes every instance of the registered H2 largest-unplaced exchange satisfying (1); the higher-tail condition is unnecessary here. The identity-order distance matrix has unequal row sums of order n² and is outside (1).

Use the uniform cofactor expansion (2) of parity-ramp-counterexample.md, with its notation T=S−J, A=T+Φ, Φ=T³(I−T²)⁻¹. Interpolate from G to F by restoring the inversion. The row sums change by O(n), uniformly, since only two distances change, so X=2F_t/n² still has row sums 1+o(n⁻¹ᐟ²). Two rows have uniformly positive overlap, including along the interpolation: at most n/8+2 distance values are below n/8, and each such distance occurs at most twice per row. For at least n/2−O(1) columns both row entries are at least n/8. The maximum entry of X is ≤2/n and every off-diagonal entry is ≥2/n². The oscillation contraction for the symmetric stochastic scaling therefore gives v_i=1+o(n⁻¹ᐟ²) uniformly. The hypotheses of the cofactor lemma hold with fixed constants.

Uniformly over all these matrices,

    ||T||_HS² ≤ 1/2+o(1),         ||Φ||_trace ≤ 1/√2+o(1).           (3)

Replacing S by X costs o(1) in Hilbert–Schmidt norm. At the endpoints, the sum of squares of X−J is

    1/n + (2/n) Σ_{j=1}^{n−1} (1−j/n)(2f(j)/n−1)².

The decreasing rearrangement of the squared terms is (1−j/n)²+O(1/n) uniformly in j. Pairing it with the decreasing weights is an upper bound by rearrangement, giving the limit upper bound 2∫₀¹(1−s)³ ds=1/2. At intermediate t the squared Hilbert–Schmidt norm is convex and satisfies the same upper bound. Finally for ρ=||T||op≤||T||HS, the trace norm of Φ is at most ρ||T||HS²/(1−ρ²) by summing over its eigenmodes. This gives the second bound.

Write V_j=Σ_{i≤n−j}v_i v_(i+j)Q(i,i+j); differentiating log per F_t in a band gives 4V_j/n². As in the counterexample proof the difference V_d−V_(d+1) receives 1+o(1) from the constant cofactor term. Indeed in v_i v_j=1+(v_i−1)+(v_j−1)+(v_i−1)(v_j−1) the two linear sums differ by boundary terms only, and the quadratic sums are o(1) since n max|v−1|²=o(1). The additive h_i+h_j terms contribute o(1) by the same telescoping, and one may set the v_i v_j factors to 1 on A at o(1) cost. For the first power T the band-sum difference is

    2(n−d)[f_t(d)−f_t(d+1)]/n² + o(1),

whose integral over the full interpolation is o(1). Here the O(1) difference of the band cardinalities, the constant −1/n, and the scaling errors are all included in o(1).

When 2d≥n both bands are matchings on the index set. The symmetrized d-band shift is a direct sum of blocks with off-diagonal entries 1/2 and zeros elsewhere. Its operator norm is 1/2. The difference of the two symmetrized shifts therefore has operator norm at most 1, and its trace pairing with Φ equals exactly the required difference of the two upper-band sums. By (3) that difference is ≥−1/√2−o(1). Integration completes (2).

A further sufficient condition for descent at every distance, including 2d<n, is (1) together with limsup ||2F/n²−J||_HS² < r₀², where r₀ is the positive root of 2r₀³+r₀²=1. A swap of two bands changes the scaled matrix by O(n⁻¹ᐟ²) in Hilbert–Schmidt norm, so the strict margin persists throughout. The general difference of band shifts has norm at most 2; the preceding proof then gives a positive lower gap since 2ρ³/(1−ρ²)<1. Neither sufficient condition covers all admissible profiles.
