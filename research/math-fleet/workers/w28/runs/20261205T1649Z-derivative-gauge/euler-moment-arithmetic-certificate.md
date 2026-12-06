# Certified Euler moment computation and Hankel-matrix inversion

Run `python arithmetic/euler-moment-kernel.py` for n=2,…,16 (even) or add `--extended` for n=20,24,28,32, at x=3/4. The only dependencies are Python's standard library. K is the Christoffel–Darboux kernel, W=v′ᵀG_n^(−1)v′, and each saved integer interval has denominator 10^10. For a positive derivative d the spectral result requires W/K³→π²d²/3. These finite certificates do not assert a limiting value.

## Accelerating the infinite Euler product

The jth moment is ∏_p f_j(1/p), f_j(z)=1+z[(1−z)^j−1]. Multiply across p≤P by summing their rigorous log intervals. For the remaining primes, use log f_j(z)=Σ_{k≥1} c_k z^k. The integers d_k=k c_k follow by coefficient comparison in f_j′=f_j(log f_j)′:

d_k=k[z^k]f_j−Σ_(1≤i<k)d_i [z^(k−i)]f_j.

The coefficient at k=1 is zero. On |z|=1/(2j) one has |f_j−1|≤(exp(1/2)−1)/(2j)<1/2, so |log f_j|<1 there for its power-series branch. Thus |c_k|≤(2j)^k. For 2j/P<1/2, the truncation after k=T in the sum over p>P has absolute error ≤2P(2j/P)^(T+1)/T by a geometric series and the integral bound on Σ_(n>P)n^(−T−1).

For k≥2 recover S_k=Σ_(p>P)p^(−k) by Möbius inversion of the partial Euler product:

S_k=Σ_(m≥1) μ_M(m)/m · [log ζ(km)+Σ_(p≤P) log(1−p^(−km))].

The bracket is nonnegative, bounded by 2P^(1−km)/(km−1). Terms km>T therefore have total absolute contribution ≤4P^(−T). The code multiplies each S_k interval by the signed coefficient d_k/k before adding it to the finite prefix.

## Interval arithmetic for ζ and logarithms

All endpoints are integers on a 2^(−B) grid with outward rounding. For integer s≥2 put η(s)=(1−2^(1−s))ζ(s). Euler's transformation writes η as the sum of 2^(−j−1) times the jth alternating forward difference of the sequence (k+1)^(−s) at k=0. Those differences are between zero and one: use the positive integral representation (k+1)^(−s)=∫₀¹ t^k (−log t)^(s−1)dt/(s−1)!, which changes the alternating binomial sum into (1−t)^j. The omitted sum after B terms is in [0,2^(−B)]. Interchanging the two finite sums gives, for (k+1)^(−s), the integer weight (−1)^k Σ_(i=k+1)^B binom(B,i) divided by 2^B. This finite identity follows by the binomial recurrence or by the negative-binomial waiting-time identity.

To enclose log(a/b) for 1≤a/b≤2, use the positive series 2Σ_{r≥0}y^(2r+1)/(2r+1), y=(a−b)/(a+b)≤1/3. The remaining sum is ≤3 times the first omitted unweighted odd power. Ratios below one use reciprocity. Exponentiate a negative log by inverting the positive Taylor sum of exp(|log|). The code checks |log|<8, and includes a tail bound by the last term once the tail ratios are ≤1/2.

The a₁ identity ∏_p(1−p^(−2))=1/ζ(2)=6/π² is independently enclosed using Machin's formula and the alternating series for arctangent. For j=2,7,15,30 independently evaluate the finite product over all p≤10000. Its omitted downward loss is at most j Σ_(n>10000)n^(−2)≤j/10000 since 1−(1−1/p)^j≤j/p. Both checks must intersect the reported infinite-moment intervals.

## Certifying the matrix observables

Let A be the rational Hankel matrix formed by rounded central moments, and δ the largest verified error of an entry. Gauss–Jordan elimination over exact rational numbers checks positivity of every Schur pivot, so A is positive definite. Since G_n−A is real symmetric with operator norm at most nδ, and ||A^(−1)||₂≤||A^(−1)||_∞, the computed e=nδ ||A^(−1)||_∞ satisfies

(1−e)A ≤ G_n ≤ (1+e)A

in the positive-semidefinite order. The program requires e<1. Inversion and the two exact quadratic forms in A^(−1) therefore give simultaneous positive lower and upper bounds for K and W. Combining endpoints outward encloses W/K³. Precision tests, moment truncation errors, matrix bounds, and all decimal output intervals use integer or rational operations.
