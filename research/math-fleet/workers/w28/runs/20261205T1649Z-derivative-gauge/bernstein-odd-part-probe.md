# One positive Euler moment sequence detects the ordinary derivative

For an integer m≥1 let o(m)=m/2^{v₂(m)} be its odd part. Fix an interior x and let b(n,k) be the binomial mixture probabilities from bernstein-two-sequence-derivative.md, expressed explicitly as finite differences of the Euler moments a_j=∏_p[1+((1−1/p)^j−1)/p]. Then for any finite d≥0,

    F′(x)=d  if and only if  (4m²+1)b(4m², floor(4m²x)+o(m)) → d.

The index lies between 0 and 4m² for all sufficiently large m. At x=3/4 it is exactly 3m²+o(m). This uses one nonnegative bin per square row. The stable particle-thinning algorithm computes every term without a signed difference.

Write n=4m², h_m=1/(2m), v=x(1−x), and z_m=o(m)/(2m)∈(0,1/2]. On compact u-intervals, the normalized beta kernel h_m K_(n,k)(x+h_m u) is φ_v(u−z_m)+o(1) uniformly in m, where φ_v is the centered normal density of variance v. The floor in the index shifts the scaled position by at most h_m. Stirling's formula and the uniform Gaussian tail control in the two-sequence proof give a bound C_x exp(−c_x u²). If F′(x)=d all the normalized tangent measures converge to d du; the integral of each shifted normal kernel is 1, giving the asserted limit.

Conversely, boundedness of the scalar sequence bounds μ([x−h_m,x+h_m])/h_m uniformly since each scaled kernel is bounded below on [−1,1], independently of z_m. Interpolation between these radii gives the upper bound at every sufficiently small radius. Each sequence h→0 has a subsequential vague tangent ν of the measures μ(x+h·)/h, with at most linear growth on symmetric intervals.

Fix any j≥0. The m with v₂(m)=j are the arithmetic progression 2^j modulo 2^(j+1). For each h in the tangent subsequence choose the nearest such m to 1/(2h). The difference is bounded in terms of j, so h_m/h→1 and z_m=2^(−j−1). Using the uniform tails,

    ∫ φ_v(u−2^(−j−1)) dν(u) = d.

The function z↦∫ φ_v(u−z) dν(u) is entire, by the Gaussian tail and linear growth of ν on the line. It equals d on the sequence 2^(−j−1) accumulating at 0 and hence equals d everywhere. To see directly that this forces ν=d du, multiply by exp(z²/(2v)): the finite measures exp(−u²/(2v))dν(u) and d exp(−u²/(2v))du now have the same bilateral Laplace transform at every z/v, hence the same characteristic function and are equal. Undo the positive Gaussian weight. Every tangent is the same Lebesgue multiple, giving both one-sided difference quotients. No subsequences are assumed to have a common rate of convergence.

One can work with a finite prime product through P in every row. Since the probability of any extra particle loss is ≤n/P, the scalar approximation error is ≤n(n+1)/P. Thus P/n²→∞ suffices here. A derivative would require convergence through the complete sequence, and finite computations alone do not supply that conclusion.

Run `node arithmetic/bernstein-two-sequence.js --odd-part` for the seven finite three-quarters rows in arithmetic/bernstein-odd-part-probe.json. The default command continues to reproduce the centered and adjacent-bin receipt.
