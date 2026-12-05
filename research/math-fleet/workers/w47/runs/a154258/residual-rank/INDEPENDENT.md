# Unbounded pointwise multiplicative rank of admissible residuals

This is an elementary integer argument for the exact A154258 witness conditions, not a prime-existence proof or a root submission. It complements (and is weaker in a different sense than) the existing fixed lower bound on distinct *least* prime factors. It avoids the fixed-modulus moment estimates, finite covering solvers, and the existing pairwise-coprime-residual search. In particular the independent residuals themselves need not be pairwise coprime.

## General near-integer lemma

Let a_1,...,a_m be distinct nonnegative integers, let r_i=n-a_i >= 2, and put D_i=product_{j != i}|a_i-a_j| (empty product 1). If r_i>D_i for every i, each r_i has some prime whose valuation there is strictly greater than its valuation in every other residual. These primes are distinct: indeed gcd(r_i,lcm_{j != i}r_j) divides product_{j != i}gcd(r_i,r_j), which divides D_i. If every valuation of r_i were at most the maximum valuation among the other residuals, r_i would divide their lcm, a contradiction. For m=1 use the lcm of the empty family equal to 1.

The stronger hypothesis r_i>D_i^2 for every i implies the m residuals are multiplicatively independent over the integers (equivalently the prime-valuation row vectors have rank m over Q).

Proof: partition the finite set of prime divisors of all r_i into m buckets, assigning each prime to an index where its valuation is maximal (break ties arbitrarily). Define b_ij to be the part of r_i supported on bucket j; thus r_i=product_j b_ij. For j!=i, b_ij divides gcd(r_i,r_j), hence divides |a_i-a_j|. Consequently e_i=product_{j!=i} b_ij <= D_i and d_i=b_ii=r_i/e_i>e_i. Suppose product_i r_i^(z_i)=1 for integers z_i. Restricting the prime valuations to each disjoint bucket gives product_i b_ij^(z_i)=1. In particular b_jj^|z_j| <= product_{i!=j} b_ij^|z_i|: rearrange the equality as a quotient and use positivity of every integer b_ij. Multiply over j to obtain product_i d_i^|z_i| <= product_i e_i^|z_i|, impossible if any z_i is nonzero. This also handles ties, zero exponents, and singleton families. The proof does not use an S-unit theorem, prime-distribution theorem, or a conjectural prime gap bound.

## Explicit Fibonacci grids

Write h>=1 and e=n mod 2. For i,j in {0,...,h-1}, choose s=6h+3-e+3i, t=2+3j, and a_ij=F_s+F_t^2. Both indices are at least 2. The Fibonacci recurrence modulo 2 has period 3, so F_t is odd; F_s is even exactly when e=0. Therefore n-a_ij is odd and the at-least-one-odd-Fibonacci condition always holds. All h^2 shifts are distinct: within a row F_t^2 increases strictly, and consecutive linear indices differ by 3, with F_(s+3)-F_s=2F_(s+1)>F_(6h-1)>=F_(3h-1)^2. The last inequality is the identity F_(2k+1)=F_k^2+F_(k+1)^2 with k=3h-1. The smallest linear index is at least 6h+2.

The elementary bound F_k<=2^(k-1) for k>=1, together with s<=9h and t<=3h-1, implies a_ij<2^(9h)=A. Put m=h^2; all D_i < A^(m-1) for m>1, and D_i=1 for m=1.

* If n>=2^(9h^3)=A^m, then n-a_i>D_i. (For m=1, n-a_i>=3 follows directly from the displayed Fibonacci bound and the odd parity.) Thus the h^2 admissible positive odd residuals have h^2 different primes that are unique strict valuation maxima within the grid.
* If n>=2^(18h^3)=A^(2m), then n-a_i>D_i^2, so the h^2 residuals are multiplicatively independent. They are all odd and at least 3.

For m>1 both inequalities follow from A^m-A>=A^(m-1) and A^(2m)-A>=A^(2(m-1)), using A>=512; the strict shift bound suffices. Taking h=floor(cuberoot(log_2(n)/18)) yields an unconditional pointwise rank lower bound h^2=Omega((log n)^(2/3)) as n tends to infinity. The corresponding distinct-prime-divisor matching uses denominator 9. No claim of a growing lower bound on distinct *least* prime factors is made. Neither independence nor a unique maximal valuation implies primality: every residual can still be composite.

## Exact finite thresholds and replay

For a fixed parity and h one can replace the coarse powers of two by
T_match=1+max_i(a_i+D_i) and T_ind=1+max_i(a_i+D_i^2).
These thresholds guarantee the stated results for every input of that parity, not merely an arithmetic progression. In particular, h=6 supplies 36 distinct-prime matches for all n>=2^1194 and 36 multiplicatively independent admissible residuals for all n>=2^2387, by the exact two-parity thresholds below. This is far beyond the existing finite prefix but covers the unrestricted tail pointwise.

An independent fast-doubling integer audit ran all 32 grids h=1,...,16 with both parities, confirmed the distinct shifts and every difference-product inequality, and separately factored four concrete instances at h=1,2, recovering exact valuation ranks 1,1,4,4. The two h=2 examples consist entirely of composite residuals, illustrating the precise limitation. The audit's h=6 results:
- even: max shift 86270121681, T_match bit length 1194, T_ind bit length 2387, SHA-256 of minimal big-endian unsigned encoding of T_ind cadcef0c12e7dd9611fcb16d81c3fee6154ec25a25cf1fb6653963fb30a45fd4;
- odd: max shift 53318841582, T_match bit length 1173, T_ind bit length 2345, SHA-256 of T_ind 9a934c11b9c05bb918b978ea7a7b410fa5cc98fc1be4fa598ca9f94220549dd4.

No Lean kernel certification has yet been obtained for the new theorem. The earlier 115-module pass applies only to its exact source commit; it cannot certify this note. The pinned compiler was not installed in the current execution environment. These are independent research lemmas, not eligible upstream proof files.

Baseline observed before this new-path write: 2964dc73a58c3ca96e07a65fc17287ec098496c4; current W47 generation 3. Prior w09 evidence and all existing research files are unchanged.
