# Independent and root review: saturated negative aspect tubes

2026-12-04. Final source SATURATED_NEGATIVE_ASPECT_TUBES.md, Git blob 174678401164daf7acbd5380ae20e70932429ecd. The correction from the reviewed 8cf1403c01a283f03bfb38a7c25ac4e7ba8781ef is typesetting only.

Root and the independent dense-finite proof agent read the complete argument. Verdict: PASS as ordinary finite-board mathematics. No Lean or official acceptance is asserted.

## Exact scope

For saturated k by n boards with n >= r k, r > 1, and a > 0 satisfying 2a(r-1+a r) < r(1+a)(r-1), one fixed eta(r,a) > 0 works for every |u+A| <= eta A, 0 < A <= a, uniformly in k and n. The existing origin disk completes a uniform neighborhood of [-a,0]. In particular the full negative diameter has such a neighborhood for r > (3+sqrt(5))/2. Explicit eta = 10^(-5) works for (r,a) = (8/3,1) and (2,7/10). This does not settle the square case or the full conjectured complex disk.

## Proof checks

The endpoint expansion integrates the true stage horizons, including the deterministic final factor. Its physical prefactor is K_k^k times the product of q_l; each factor remains nonzero. The bare empty mass lower bound decreases with A and increases with the long aspect. The exact cancellation l(1-b_l)/q_l = A l/(d+l) supplies the improved bound a/r.

The induction family is closed under conditioning on exact endpoint choices: their occupied intervals only add nonnegative real background. For the site-ratio disk, the coefficients h_l and 1-h_l are real and nonnegative. Multiplying such factors yields D_j = c_j + (1-c_j)y_j, |y_j| <= E, because every term with at least one disk factor has modulus at most E when E < 1. No independence of the complex ratios is required.

Monotonicity of c_j gives C >= b+(1-b)t for the conditional tail average t. Taking the worst possible real part yields d(t) = b-(1-b)E+(1-b)(1+E)t. Comparing the affine numerator E+(1-E)t at both endpoints of [0,1] proves its bound by d(t). The strict E < b/(2-b) pays the empty-state normalizer uniformly. The relative mass perturbations cost at most delta in the total normalizer, using sum p_i|D_j| <= 1.

This proves the sum of absolute endpoint probabilities over each tail, a stronger statement than the modulus of the summed tail. That distinction makes the next step valid: sequential conditioning on exact endpoints bounds joint occupation events by products of tail bounds. Frozen choices stay within the same real-background family. The first conditional factor uses the current system's newly proved tail bound; every subsequent factor uses a smaller system.

The falling-factorial reciprocal expansion is finite and exact. The factors t! from the forward difference cancel those in the binomial coefficient, leaving exactly the rising denominator (Q+2) through (Q+t+1). Bounding its factors below by (1-delta)Q_0 gives the stated geometric sum. Combining it with the perturbed leading denominator proves the original site-ratio disk and closes the induction without assuming that disk at the current size.

Finally, 2s_0 < b is equivalent to the theorem hypothesis, and is exactly the condition that s_0/(1-s_0) < b/(2-b). The strict gap permits E, B and delta in that order. The displayed threshold at a=1 and the a<1/sqrt(2) threshold at r=2 follow by direct algebra. Root independently reran the rational certificate; both explicit parameter triples passed with exit status zero.
