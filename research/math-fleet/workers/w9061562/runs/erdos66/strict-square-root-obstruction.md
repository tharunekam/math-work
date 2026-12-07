# A strict mean-square obstruction for the ordered logarithmic representation count

Let A be any subset of the nonnegative integers, let r(n) count ordered pairs of elements of A summing to n, and put L(n)=log(n+1), with the natural logarithm. For every fixed c>0,

    limsup_{N→∞}  [Σ_{n≤N}(r(n)−cL(n))²] / [c Σ_{n≤N}L(n)]  ≥  1 + 5·10⁻¹³.       (1)

Consequently the limsup of |r(n)−cL(n)|/sqrt(cL(n)) is at least sqrt(1+5·10⁻¹³). The stated constant is deliberately conservative. There is no assumption that the normalized representation function converges.

In particular the band in dyadic-search.md, with t=floor(log₂(n+1)) and |r(n)−t|≤ceil(sqrt(t))+4, cannot hold at all arbitrarily large finite horizons, even when the witnesses may depend on the horizon. Its 9,864-target certificate remains valid. Its coefficient at the square-root scale is exactly one, since c=1/log 2 and floor, ceiling and the additive four cost O(1). Erdős 66 itself permits errors of size o(log n), including errors larger than the scale ruled out here.

## The local analytic estimate

Let D be the complex disk with center 1 and radius 1/2, with normalized area measure μ. Put h(z)=(Re z)^(-1/2). Every holomorphic f on D satisfies

    ∫_D ||f(z)|²−h(z)| dμ(z) ≥ 10⁻⁶.                                      (2)

Suppose the integral is smaller. Since h≤sqrt(2), the normalized integral of |f|² is less than 2. The disk submean inequality, using disks of radius 1/8, gives |f|≤sqrt(32)<6 at distance at most 3/8 from 1. Cauchy's derivative bound with radius 1/16 gives |f'|≤96 at distance at most 5/16. If |f(z₀)|≤1/2 for some |z₀−1|≤1/4, then |f|<3/4 on the radius-1/400 disk about z₀. There h>0.8, so the integrand is greater than 0.23 on a disk of normalized area 1/40000. This already exceeds 10⁻⁶. Thus |f|>1/2 throughout the central quarter disk.

On that disk u=log|f|² is harmonic, and |u−log h|≤4||f|²−h| by the mean-value theorem for log. The averages of u on the concentric disks of radii 1/4 and 1/8 agree. The sum of the errors made in replacing those averages by averages of log h is less than 4(4+16)·10⁻⁶, since those disks have μ-measures 1/4 and 1/16. But Δ log h=1/(2(Re z)²)≥8/25 there. The function log h−(8/25)|z−1|²/4 is subharmonic, and its concentric disk averages increase with radius. The larger average of log h therefore exceeds the smaller by at least (8/25)((1/4)²−(1/8)²)/8=3/1600. This contradicts the preceding error estimate and proves (2).

## Radial estimates for the generating functions

Write F(z)=Σ_{a∈A}z^a, G(z)=cΣ_{n≥0}L(n)z^n, E=F²−G, and e(n)=r(n)−cL(n). All series converge absolutely on compact subdisks. Circle integrals and norms below use normalized angle measure.

Let K be the left-hand side of (1). If K is infinite there is nothing to prove. Otherwise for 0<x<1 put T(x)=cΣL(n)x^n, Q(x)=Σe(n)²x^n. By Abel summation of nonnegative prefix sums, limsup Q(x)/T(x)≤K as x→1. Explicitly, multiply each sufficiently late prefix inequality by (1−x)x^N and sum; any finite initial correction is negligible. Elementary Riemann summation gives, for fixed v>0,

    T(exp(−v/N)) ∼ (cN/v) log N.

For example after splitting log(n+1)=log N+log((n+1)/N), the absolute total from the second term is O_v(N), by integral comparison with |log t|exp(−vt). Cauchy–Schwarz gives |Σe(n)x^n|≤sqrt(Q(x)/(1−x))=o(T(x)). Therefore F(x)²=T(x)(1+o(1)), including for sets A without a previously assumed pointwise asymptotic.

For 0<r<1 let S(r)=F(r²). Parseval gives ||F_r²||₁=S(r) and ||E_r||₂²=Q(r²), where the subscript denotes restriction to the radius-r circle. Summation by parts gives (1−z)G(z)=cΣ_{n≥1}log(1+1/n)z^n. Consequently ||G_r||₁=O_c((1+log(1/(1−r)))²)=o(S(r)), using the integral of 1/|1−r exp(iθ)|. The triangle inequality now gives ||E_r||₁≥(1−o(1))S(r). As S(r)²∼T(r²), it follows in particular that K≥1. Expanding a square gives

    limsup_{r→1} ∫ (|E_r|/S(r)−1)² ≤ K−1.

The pointwise inequality ||F_r|²−|E_r||≤|G_r| and Cauchy–Schwarz therefore yield

    limsup_{r→1} ∫ ||F_r|²/S(r)−1| ≤ sqrt(K−1).                            (3)

## Use all nearby radii

Put B_N=sqrt(cN log N/2). For each real angle θ the function

    f_{N,θ}(z)=F(exp(−z/N) exp(iθ))/sqrt(B_N)

is holomorphic on D. Write s=Re z and r=exp(−s/N). Rotation invariance removes the imaginary part of z in a circle average. For each z in D,

    ∫_θ ||f_{N,θ}(z)|²−h(z)|
      ≤ [S(r)/B_N] ∫_θ ||F_r|²/S(r)−1| + |S(r)/B_N−s^(−1/2)|.

The radial estimate gives S(r)/B_N→s^(−1/2). The left side is bounded by S(exp(−1/(2N)))/B_N+sqrt(2), bounded independently of N for large N. Fubini, (2), (3) and the bounded reverse Fatou inequality now give

    10⁻⁶ ≤ (∫_D h dμ) sqrt(K−1) ≤ sqrt(2) sqrt(K−1).

Squaring proves (1). In the equality-scale argument without numerical constants the same obstruction follows from normality on compact subdisks and the nonharmonicity of log h.

Finally, if the stated fixed band were feasible to unbounded horizons, take a diagonal subsequence of the corresponding binary indicators stabilizing on each initial segment. The count at n depends only on the first n+1 bits. The resulting set would satisfy the band everywhere, so its K would be at most one, contradicting (1). This is a mathematical proof of the obstruction. The earlier finite prefix data and kernel receipts have a different scope, as identified in their files.

## References and scope

Erdős and Sárközy studied square deviations of ordered representation counts from prescribed smooth functions in *Problems and results on additive properties of general sequences*, Parts I and II. [Part II, Acta Mathematica Hungarica 48 (1986), 201–211](https://www.renyi.hu/~p_erdos/1986-12.pdf). The initial coefficient-one Parseval argument on this branch is in [fluctuation-frequency.md](fluctuation-frequency.md). Analytic discrepancy between holomorphic moduli and prescribed curved metrics is also used in Hedenmalm's hyperbolic zero-packing problem; see [Aron Wennman's discussion of hyperbolic discrepancy](https://people.kth.se/~aronw/Publications/thesis_wennman.pdf). The metric, discrete application, and constants above are given explicitly for this argument. No priority or complete root solution is claimed.
