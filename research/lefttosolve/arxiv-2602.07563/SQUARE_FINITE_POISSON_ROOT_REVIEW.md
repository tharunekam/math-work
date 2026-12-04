# Root and independent review: exact finite-square Poisson product and tube

2026-12-04. Source SQUARE_FINITE_POISSON_TUBE.md, immutable blob 8fc93a083c822fd2a908604c02876aa54cdedc4a. Root and the independent saturated-negative proof agent read the complete proof and checked the finite normalization against SQUARE_SPACINGS_POISSON_PROFILE.md. Verdict: PASS as ordinary mathematics.

The literal transform is nonzero when t=k^2(1-u) has real part at least one and |Im t| <= sqrt(Re t)/256, at every finite rank. The stronger reciprocal criterion is also proved. The positive-axis bounds give log S_k(x) <= 64 sqrt(x) for all x>0 and log S_k(x) >= sqrt(x)/(512e) for k>=2, 1<=x<=k^2. Their limiting counterparts follow from the established local uniform convergence. These statements leave the rest of the physical disk unresolved.

## Exact representation

Summing the finite row recurrence yields the displayed first-order polynomial equation, including its constant and top-degree coefficients. Along the logistic flow the derivative of the discounted reward times G_s has the negative next-row term. This is the correct sign for the one-jump expectation.

The terminal holding term vanishes even if c_s is negative: its reward grows at rate (k-s)(-c_s)=1-ks/t<1, while the holding survival decays at rate one and the flow remains bounded. When c_s is nonnegative the reward grows at most polynomially. The global flow denominator is continuous across jumps. Its powers drop by one at every jump, leaving exactly one factor per Poisson jump in the finite product.

Expanding this finite product produces a positive measure in the reciprocal coordinate lambda=1/t. Finiteness at every positive real lambda provides local domination throughout Re lambda>0. The resulting identity is therefore an analytic identity on that half-plane, not a formal expectation outside its convergence domain.

## Bounds for every rank and scale

For x<=k^2, the real logistic flow preserves [0,1]. The proposed exponential supersolution satisfies the required differential inequality, and backward one-jump comparison proves the finite polynomial bound.

Root checked the small-x and high-row bound c_s>=s/(2x), the early-row construction D_s=1+log(L/s), and the inequality obtained by writing exp((1-y)v)>=1+(1-y)v. The adverse finite-rank term is paid by A_s/k<=1/8<1-2/e. The threshold x<=k^2/4096 ensures every stated size condition, including L<k. Monotonicity and the exact value S_k(k^2)=k^(k-1)/(k-1)! cover the intervening scales. For x>=k^2 the physical transform is an ordinary nonpositive exponential tilt, so F<=1 gives the remaining global bound.

For the lower bound, the gamma time event has probability at least 1/8 by its first two moments. On that event at least k/2 product factors have integrals at least ell/(2e). Jensen's inequality and log(1+d)>=d/2 give ell/(64e), and ell>=sqrt(x)/8 supplies the stated constant. The argument includes k=2 and the endpoint scale x=1.

Finally the exponentially tilted positive measure has finite first moment by Jensen at a/2. The upper bound on log S supplies 128 sqrt(2)|b|a^(-3/2) for the characteristic-function error. In the displayed t tube this is strictly less than one, uniformly in rank. The same positive lower bound passes to the limiting profile, since the real normalizing transform is at least one.

No numerical zero search, asymptotic transfer rate, new Lean verdict, or official catalog acceptance is used or asserted.
