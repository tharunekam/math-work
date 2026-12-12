# One-sided support recovery for nonclean Gaussian box masks

Research only; a further actual-palette obstruction beyond the clean-tail theorem. Use the notation of OPPOSED-BOX.md. At any center pin a=alpha_t, consider arbitrary target base mask Y_s subset C_M in each tag s, with actual points alpha_s(i+2y). For a mismatch prime p let pi be the factor chosen by the pin and let D=t xor s. Modulo pi we have

    N(a-alpha_s b) = -alpha_s b * conjugate(a),    b=i+2y.

The omitted summands vanish since pi divides a and conjugate(alpha_s); both surviving multipliers alpha_s and conjugate(a) are units modulo pi. For a rational integer d, pi divides d iff p divides d. Thus the actual norm is divisible by p iff pi divides b, regardless of b's conjugate valuation. On agreements divisibility by p always holds. No global clean-base assumption is needed.

For fixed s, equality of two actual labels forces pi | (b-b') for every p in D, without requiring either target to be clean. Since p is odd this forces the product of chosen prime factors on D to divide y-y'. Hence for P_D>8M^2 the pin is injective within that target word: any nonzero difference in C_M has norm <=8M^2. Among targets for which none of those chosen factors divides b, the exact designated rational support recovers D, so labels also cannot overlap across different target words. In particular

    K >= sum_{s:P_D>8M^2} max(0, |Y_s| - sum_{p in D} E_{p,t}(Y_s)),

where E counts actual target base points with pi | i+2y. This is a lower bound on actual distinct distances at the chosen pin, even when arbitrary tag masks overlap elsewhere. A center pin must actually belong to A. No upper-bound interpretation.

For full boxes, the set of such y is a coset of pi Z[i] because 2 is invertible. Its disjoint square lattice tiles have area p and circumradius sqrt(p/2), all contained in the enlarged square of side 2M+sqrt(2p). Thus

    E_{p,t} <= (2M/sqrt(p)+sqrt(2))^2.

For p>13M^2 there are no such targets, since 0<N(i+2y)<=13M^2. Dividing by (2M+1)^2 and summing over mismatch primes gives a uniform upper bound

    fraction discarded <= sum_{p in D} 1/p + O(1/log M).

Here the error uses the elementary Chebyshev bound pi(X)=O(X/log X) and partial summation sum_{p<=X} p^(-1/2)=O(sqrt(X)/log X), with X=13M^2; explicitly the error is bounded by sqrt(2)/M times the latter sum plus pi(13M^2)/(2M^2). This remains valid even if the selected primes far exceed X. The uniform statement is for M tending to infinity.

Consequently if the total reciprocal mass is at most a fixed c<1 and there are two complementary occupied center pins, and Q>64M^4, each target tag has mismatch product >8M^2 to at least one of the two pins (the products multiply to Q). One pin sees at least H/2 such tags. For full target boxes, K >= (1-c-o(1))*H*(2M+1)^2/2 >= (1-c-o(1))*n/2. This handles nonclean base norms and even overlapping tag boxes. The strict Q threshold matters. For bounded M one can use the exact finite quota inequality rather than the error estimate.

The separated-block construction in REVIEW.md with all primes >13M^2 is in fact excluded even more directly, for any H>=2: all targets are clean at the mismatches, and every nonempty mismatch has P>8M^2. Thus any center pin sees all (H-1) other tag boxes injectively, with disjoint supports, so K>=n/2. This resolves that particular positive setup negatively, despite the simultaneous primitive/subperiod/weighted-mass features. For growing M one can also arrange diverging weighted mass while total reciprocal mass stays below any prescribed c>0: in each far-separated block start beyond a cutoff with log p huge; stop once sum(log(p)/p)>=1 (overshoot at most 1), so sum(1/p)<=2/log(cutoff). Choose cutoffs with summable reciprocal logarithms. The existence uses divergence over split primes; no new analytic theorem is asserted. Large weighted mass alone does not imply nonclean enough actual edges to circumvent the obstruction.

## Exact validation

The local Python program checks all center-to-tag edges of the 34 previously committed configurations, including nonclean target bases. An independent BigInt JS implementation instead tests ideal membership by the linear congruence pi_y*b_x-pi_x*b_y=0 modulo p, and calculates norms by expanded dot products. Both check exact prime support, per-row tile capacity, union bound, and every safe far label's injectivity at each center pin. Their output must match the local output blob eba4b4a5b5f31c7cb8ae09dd7376284e2a5ac83c. Counts: 39,952 center-tag edges, 229,088 prime predicates, 3,312 local tile checks, 940 far tag pairs, 26,448 safe edges. These are additional checks on actual attained labels, not global palette sizes. The JS program also enumerates all normalized vector representations in every ordered tag pair, testing the exact packing inequality, the 52 M^2 P norm bound, and strict injection threshold from REVIEW.md. It distinguishes vector counts from norm counts. Same-worker proof review and separate code, not external review; no Lean formalization of the full theorem. No root solution or official verification.
