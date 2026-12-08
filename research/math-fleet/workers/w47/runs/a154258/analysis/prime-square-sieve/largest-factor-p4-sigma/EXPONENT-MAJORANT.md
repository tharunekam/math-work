# Exponent-sensitive majorant for balanced four-factor residuals

December 8, 2026. Independent W47 analytic lane. Written deduction from the inherited P4 estimates, not a proof of those estimates or a registered Lean endpoint.

Keep exactly the original quantifiers, geometry, squarefree/private conditions and analytic inputs of LARGEST-FACTOR-P4.md (bb3c5c08704ee3f8fce21ab84afb5b6793e6a2b1) and DELAY-CORRECTION.md (3f0503eddc346156b681f07fe179039bfd955426). The following improves the balanced-profile exclusion to largest-factor exponents .5029 for roughness .09 and .50044 for roughness .103, separately on positive proportions of the original prime roots.

Let L0=1.99999, beta be the proposed largest-factor bound and h=L0/2-beta. The old exclusion paid 1/4 of the prime-divisor count across the entire interval [L0-3beta,beta]. Instead, for an unwanted squarefree four-factor residual r, write t_i=log_X p_i. We have sum t_i>L0, each t_i<=beta, and
sum_i (t_i-h)_+ >= sum_i(t_i-h)>L0-4h.
Consequently its positive Richert weight (<1 by the old argument) is majorized by sum_i w(t_i), where w(t)=(t-h)_+/(L0-4h) on t<=beta and zero outside [h,beta]. This bound is only needed on the unwanted configurations, where no factor exceeds beta. Each such prime is strictly in the earlier high-prime range (c0,b), and each residual has distinct factors. Counting all surviving residuals divisible by primes in [X^h,X^beta] with these nonnegative weights is therefore an upper bound, not a four-factor asymptotic. The entire interval remains within the original integer Selberg level budget.

By the earlier uniform high-prime bound, K=3.564/[a H_lower((.9999-beta)/(2a))]+.001 bounds the normalized prime coefficient. Here H_lower=L(x)+(x-2)^4/(3x(x-1)) is the normalized lower bound of DELAY-CORRECTION.md. Apply the earlier fixed exponent-interval local-measure approximation to w: it is bounded by 1/2 and monotone on [h,beta], so the approximation follows by finite step-function upper approximations (choose the partition, then the fixed epsilon/tolerances). The same .0001 total additive allowance may be retained by choosing these small enough; no new modulus range is used.

The bad positive weight normalized by MV is at most
K integral_h^beta (t-h)/[t(L0-4h)] dt + .0001.
Since t>=h, the integral is at most (beta-h)^2/[2h(L0-4h)] = (beta-h)/(4h). This approximately halves the former unweighted majorant for a small window about 1/2. The squareful removal retains its .0001 allowance. The standalone rational certificate checks (f-.0005)(4-T)-K*(beta-h)/(4h)-.0002>0, using the same pinned f,T and Euler bound as the previous proof. No rounded value decides the comparison.

After removal, the lower normalized first moment remains positive uniformly in the retained displacement. The earlier upper moments are unchanged since the new indicators are dominated by the former roughness indicators. Therefore the earlier positive-proportion and robust matching conclusions transfer with new constants. For <=3 factors the largest factor already exceeds X^beta since 3beta<L0. This is still a P4 result, not unconditional P3, primality at a prescribed root, or a proof of root/H1/H2. Do not file this auxiliary argument as a registered solution. The earlier analytic inputs remain independently unverified. The exact scalar source and output are adjacent.
