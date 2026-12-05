# Repeated gaps constrain logarithmically flat sum representations

Write r(n) for the ordered sum representation count of a set A of nonnegative integers. Assume r(n)/log n → c>0. The assumption forces c>0 whenever the nonzero limit exists, because the quotient is nonnegative for n≥2.

**Obstruction.** Fix η>0. There cannot be arbitrarily large integers N for which disjoint arithmetic progressions in A∩[N,2N], all of one common positive difference d=d(N) and each of length at least η log N, together contain at least η√(N log N) terms. Both the difference and the locations of the progressions may change with N. This prohibits concentration in long runs even when a scaled density limit and residue tests hold. The hypothesis does allow shorter progressions and changing differences within each window.

## Weighted square-error estimate

Use normalized Haar measure on the unit circle. For N≥2 put ρ=exp(−1/N), H₀=0, H_n=∑_{k=1}^n 1/k, and define

    F(z) = Σ 1_A(n) zⁿ,
    G(z) = Σ H_n zⁿ = −log(1−z)/(1−z),
    E(z) = F(z)² − c G(z).

These series converge absolutely on |z|=ρ. Write B_N=c∫|G(ρe^{iθ})| dθ/(2π), and, for h≥0, define

    C_h = Σ_{a∈A, a+h∈A} ρ^(2a+h).

The following inequality holds for every N. The positive part of x is denoted x₊.

    Σ_{n≥0} (r(n)−c H_n)² ρ^(2n)
        ≥ (C₀−B_N)₊² + 2 Σ_{h≥1}(C_h−B_N)₊².                (1)

Indeed the Fourier coefficients at ±h of |F|² are C_h. The reverse triangle inequality gives ||E|−|F|²|≤c|G|, so each Fourier coefficient of |E| differs from its corresponding C_h by at most B_N. Apply Bessel's inequality to |E| and Parseval to E. First use finitely many coefficients, then increase their number. All coefficients and C_h are taken on the same circle, so no truncation of A or boundary correction is involved.

Since Re(1−z)>0 and |1−z|≥1−ρ on the circle, |log(1−z)|=O(1+log N). The identity |1−ρe^{iθ}|²=(1−ρ)²+4ρ sin²(θ/2) bounds its reciprocal by O(1/(N⁻¹+|θ|)) on −π≤θ≤π. Thus B_N=O_c((1+log N)²).

Under the assumed limit the left side of (1) is o(N log² N). In fact H_n/log n→1, and Σ log²(n+2)exp(−2n/N)=O(N log² N): split at N, then group n in [jN,(j+1)N) for j≥1 and sum the exponential tail. An arbitrary small tail bound |r(n)−cH_n|≤ε log(n+2), together with the finite prefix, gives little-o.

Now suppose the disjoint progressions in the obstruction exist. For each 1≤k≤⌊η log(N)/2⌋, at least half of their combined terms have another term k d ahead in the same progression. These ordered pairs are distinct because their first terms are distinct. Their exponential weights are at least e⁻⁴. Hence C_(kd)≥(η e⁻⁴/2)√(N log N). These are distinct nonzero lags. Since B_N=o(√(N log N)), summing their squared contributions in (1) gives a fixed positive multiple of N log² N, a contradiction.

## Stability at the square-root error threshold

M=C₀=F(exp(−2/N)). From M²=Σ r(n)exp(−2n/N) and the assumed limit one obtains M²∼(c/2)N log N. For the logarithm-weight sum, terms with δN≤n≤KN have log n/log N→1 uniformly for fixed δ,K>0; the initial δN terms and the exponentially decaying tail contribute arbitrarily small normalized mass as δ↓0 and K↑∞. The same estimate applies to r by asymptotic equivalence.

It follows from (1) that the weighted squared error divided by M² has liminf at least 1. If this ratio tends to 1 along a sequence of scales, then max_{h≥1} C_h/M→0 along that sequence. More generally, if along some scales a nonzero lag has C_h≥αM with fixed α>0, the liminf along those scales is at least 1+2α². Pairwise distinct positive lags contribute additively. The same normalized conclusions hold if H_n is replaced by log(n+1), since their pointwise difference is bounded, giving weighted L² norm O(√N)=o(M).

The square-root lower bound alone is classical. Erdős–Sárközy, *Problems and results on additive properties of general sequences II*, review the mean-square bound on p. 201. Chen–Tang, *On a theorem of Erdős and Sárközy*, Theorem 1, prove the pointwise limsup constant at least 1. Formula (1) keeps the individual repeated-gap contributions that disappear when only the zero frequency is used. The arithmetic-progression exclusion is a consequence of the witness hypothesis. It neither gives a witness nor excludes arbitrary sets.

Sources: https://www.renyi.hu/~p_erdos/1986-12.pdf and https://doi.org/10.5486/pmd.2013.5536 .

## The macroscopic gap distribution in square mean

There is a stronger constraint on gaps comparable with N. Let D_N(s) take the value C_|h| / log N on [(h−1/2)/N, (h+1/2)/N) for each integer h. Then D_N converges in L²(ℝ,ds) to c times the inverse Fourier transform of (1+t²)^(-1/2), under the convention that the forward transform is ∫f(s)exp(ist)ds. Equivalently the limiting profile is c K₀(|s|)/π, with its value at zero immaterial. This describes a root-mean-square distribution of actual weighted gap counts, including their normalization.

For the proof, write g_h for the h-th circle Fourier coefficient of |G(ρe^{iθ})|. The pointwise contraction ||F|²−c|G||≤|F²−cG| and Parseval give

    Σ_{h∈ℤ} |C_|h|−c g_h|² ≤ Σ_{n≥0}(r(n)−cH_n)²ρ^(2n) = o(N log² N).

It remains to determine the limit of the step function U_N with values g_h/log N. On the principal interval |t|≤πN set V_N(t)=|G(ρe^{it/N})|/(N log N); extend V_N by zero. The bounds for G above give V_N(t)≤C/(1+|t|) independently of N≥2. For fixed t, N(1−exp((-1+it)/N))→1−it and the principal logarithm divided by log N tends to −1. Consequently V_N→(1+t²)^(-1/2) in L² by dominated convergence.

The Fourier transform of U_N on a fixed compact t interval is sinc(t/(2N)) V_N(t) for sufficiently large N, where sinc(u)=sin(u)/u, sinc(0)=1. Indeed the integral on each step gives the sinc factor and the remaining sum is the circle Fourier series of |G|. For fixed ρ this function is smooth: −log(1−z) has no zero on |z|=ρ, so its modulus has an absolutely convergent Fourier series there. Parseval also gives ∥U_N∥₂²=(2π)⁻¹∫ V_N(t)²dt. Thus the transformed U_N converge in L² on compact sets, and their total L² norms converge to that of the indicated transform limit. Compact approximation of the limit and equality of limiting norms give global L² convergence. Plancherel and the preceding coefficient inequality finish the proof. The transform description suffices without using the Bessel-function identity.
