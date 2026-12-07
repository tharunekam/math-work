# A solution must change representation counts on more than a sparse exceptional set

Write L(n)=log(n+1), using natural logarithms. Suppose A solves the original ordered-pair problem with positive constant c, and set e(n)=r_A(n)−c L(n). Then

1. The limsup of the prefix mean-square ratio Σ_{n≤N} e(n)² / (c Σ_{n≤N} L(n)) is at least 1.
2. For every fixed 0≤κ<√c, the limsup of (log N)/N times the number of n≤N with |e(n)|>κ√L(n) is infinite.

Consequently a solution cannot retain bounded additive error from c log n outside O(N/log N) exceptions. In particular, correcting only the exceptional outputs of the coded-shift example cannot work, even if one replaces its input set entirely. Align c with the example's 2/log 2 when making this comparison. The fluctuation scale √log n is still smaller than the o(log n) window permitted by the original problem.

The later [strict-gap theorem](strict-square-root-obstruction.md) improves the coefficient one to 1+5·10⁻¹³, with no root assumption for its prefix energy bound. Under a pointwise root this improves the exception conclusion to every κ<sqrt(c(1+5·10⁻¹³)), including κ=√c. In the last paragraph of the proof below, compare (κ²+Bδ²)/c to this improved bound. [Nearby oscillations](nearby-oscillations.md) supplies a quantitative local version.

## Proof

Use normalized arc measure on the circle, radius 0<r<1, and write F(z)=Σ 1_A(n)z^n, G(z)=cΣ L(n)z^n. The coefficient of F² at n equals r_A(n); all series converge absolutely on this circle. The L1 norm of F(re^{iθ})² is the L2 norm squared of F(re^{iθ}), hence equals F(r²) by Parseval.

By summation by parts, (1−z)G(z)=c Σ_{n≥1} log(1+1/n) z^n. Its modulus is at most c log(1/(1−r)). Since |1−r exp(iθ)|²=(1−r)²+2r(1−cos θ), the normalized integral of 1/|1−r exp(iθ)| is O(1+log(1/(1−r))) near r=1. Thus the L1 norm of G on this circle is O(log²(1/(1−r))).

The root hypothesis implies F(x)²=Σ r_A(n)x^n ∼ c Σ L(n)x^n as x→1 from below, by splitting at a fixed index and using the divergent denominator. For x near 1, the latter sum is at least a constant times (1−x)^{-1} log(1/(1−x)), by taking n between (1−x)^{-1} and 2(1−x)^{-1}. So the L1 norm of G on radius r is o(F(r²)). Triangle inequality followed by Cauchy–Schwarz gives
`||F_r²−G_r||₂ ≥ ||F_r²−G_r||₁ ≥ (1−o(1)) F(r²)`.
Applying Parseval and squaring yields
`Σ e(n)² r^(2n) ≥ (1−o(1)) c Σ L(n) r^(2n)`.
If the limsup in conclusion 1 were less than 1, eventually every prefix sum of e² would be at most a fixed smaller fraction of the corresponding prefix of cL. Summing prefix sums with weights (1−x)x^N would give the same strict bound on the Abel sums up to a negligible finite initial contribution, a contradiction.

For conclusion 2 suppose the exceptional count up to N were ≤B N/log N for all sufficiently large N. Off the exception, e(n)²≤κ² L(n). On it, convergence in the root implies that for any δ>0, all sufficiently large n have |e(n)|≤δ L(n). The finitely many earlier terms only contribute O(1). Summing to N and using Σ_{n≤N}L(n)∼N log N gives a limsup at most (κ²+Bδ²)/c in conclusion 1. Take δ small enough to make this less than 1.

## Literature and verification scope

Erdős and Sárközy, *Problems and results on additive properties of general sequences II*, Acta Mathematica Hungarica 48 (1986), p. 201, recall their earlier general theorem excluding o(N F(N)) squared error for a broad class of smooth F. See https://www.renyi.hu/~p_erdos/1986-12.pdf . The calculation above records an explicit logarithmic specialization and its exceptional-count consequence. No priority claim is made. This is a mathematical proof in the research branch; its analytic steps have no Lean checker receipt here.
