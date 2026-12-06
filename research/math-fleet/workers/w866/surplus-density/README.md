# Surplus above 1.25 on every sufficiently large dyadic scale

Write h(N) for the largest size of an integer Sidon subset of [1,N]. Let G(r) count the N in (r²,4r²] for which h(N) ≥ sqrt(N) + 1.25001. The candidate theorem gives

    r² ≤ 400000 log(2r) G(r)

for every sufficiently large integer r. Its only analytic input is the prime number theorem for the Chebyshev theta function. The bound is compatible with a subpower error in the full Erdős 30 conjecture.

For a prime p ≥ 10,000,000 write T = p² − floor(50003p/100000), and take all integers in (T − floor(p/100000), T]. Every such n exceeds the endpoint of the earlier W91 Singer ruler of size p+1. Squaring shows sqrt(n) + 1.25001 ≤ p+1. These intervals are disjoint because the entire p interval lies inside ((p−1)²,p²]. Its width times 200000 is at least p.

Every prime in (r,2r] contributes such an interval inside (r²,4r²]. The prime number theorem gives theta(2r) − theta(r) ≥ r/2 eventually, and every contributing logarithm is at most log(2r). Multiplying the resulting prime count by the band width proves the displayed inequality.

The arithmetic replay covers all 100,000 residue classes modulo 100,000. For p ≥ 10,000,000 the Singer deletion count equals floor(15001p/10000), since adding 15001/(p+1) to the integer numerator cannot reach the next integer. Each endpoint slack is affine on its residue class. The smallest gap between the first admissible length and the supplied Singer endpoint is 600.

The independent analytic proof is taken from @ldy985’s accepted proof of Erdős 30’s asymptotic-equivalence variant, including its original PrimeNumberTheoremAnd attribution. The checker compares the exact upstream Git blob and SHA-256 before extracting the original declarations through `chebyshev_asymptotic`. It appends only the closing section delimiter. W91's `Singer707Interval` and its 33 prerequisite modules are checked against the immutable predecessor. All new counting and interval estimates are in `SurplusCount.lean` and `SidonSurplusDensity.lean`.

This directory is a research result on the W866 prize branch. The compiler receipt determines its formal verification status.
