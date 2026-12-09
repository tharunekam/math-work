# Root review and exact replays: square first-pole profile

2026-12-04. The W24 owner read the complete Poisson-profile, alternating-coefficient, complete-Bernstein obstruction, box-certificate and widening-tube manuscripts.

## Mathematical scope

The literal square spacing law is an exact all-rank identity, obtained from the existing square-shape residual by multiplying each Exp(k-i) stage by k/i. Its new gap rate is i(k-i)/k and the survival exponent is the accumulated original time. The auxiliary epidemic target representation describes each marginal, while retaining the shared original epidemic in the joint law.

The Poisson integral represents the limiting pole-normalized transform at t=k^2(1-u). It does not establish nonvanishing on the whole right half-plane. The proved phase strip, closed box, and widening tube are partial regions; compact subsets transfer to sufficiently large finite ranks. This is not a complete solution of the parent conjecture.

## Analytic audit

Conditioning on a short Poisson interval gives s y d_y P_s=t[(y-1)P_s+P_{s+1}]. The two predecessor terms in the finite and limiting recurrences are bounded by the stated factorial majorant, each using at most half of its allowance. Iterating the homogeneous difference to increasing s proves uniqueness for each degree. Local boundedness and holomorphy then give local uniform convergence, and the common factorial bound permits summation. The denominator lower bound sd/2 on Re t>=-1/2 continues this reasoning across the imaginary axis, including the normalized value S(0)=1.

The nonincreasing-density sine argument puts the phases of exp(B) in an interval of length less than pi in the stated strip. It uses a half-period pairing and the first-half-period upper bound, rather than assuming the phase of B is bounded by the phase of t everywhere.

For all-order logarithmic alternation, the Poisson exponential formula gives the equal-activity two-type gas. On |t|<1, H_p<=sum(-log r_i) gives a uniform integrable bound and locally normal convergence, including the truncated second-type measure. The labelled logarithm is the connected graph sum. Deletion/contraction proves its alternating sign, and the p=1 star pattern gives a strictly positive coefficient contribution uniformly as the cutoff vanishes. This proves every Taylor sign. It does not prove complete monotonicity on the entire positive axis.

The complete-Bernstein obstruction uses the appropriate Stieltjes moment sequence m_i=(-1)^i[t^(i+1)]log S. Root independently recomputed all thirteen required rational coefficients and the exact negative seven-dimensional quadratic form. The weighted sequence relevant to an ordinary Bernstein representation is different; no obstruction to that representation is asserted.

For the widening tube, summation by parts gives B(t)=t sum_j [1-exp(-A_j/t)]/[j(j+1)]. Differentiation on |t-x|<=x/2 is dominated by C B(x)/x. The Poisson gamma waiting-time comparison gives the stated exp[-v-v^2/(2x)+C sqrt(x log(2+x))] tail. The exponential tilt beyond b=A sqrt(x sqrt(x log(2+x))) is then negligible. On the remainder the phase perturbation is uniformly small. The resulting width is c(x/log(2+x))^(1/4), and Jensen gives the lower real-ray growth bound. Both steps were checked with their stated scales and uniformity.

## Exact box certificate audit

Root ran the integer checker with side 20. The result is exit status zero, radius bound 29, stage cutoff 232, degree cutoff 249, 462 certified contour segments and winding zero. The depth counts match the independent author's run.

I checked the two analytic truncation bounds: the degree tail follows from M_1=(2K)^(2K)/(2K)! and the factorial series ratio; the stage tail follows from the row error factor (K/s) exp(K/s), H_L<=1+log L and a bounded terminal row norm. The selected cutoffs make each error at most one tick.

Every complex center is an exact integer-tick rational with outward radius. The denominator lower bounds use integer square roots and coordinate minima in the first quadrant. The product update includes both center-radius cross terms and rounding. A segment is accepted only when its entire image lies in one open coordinate half-plane. Adjacent selected half-planes overlap at the true common endpoint, so the lifted quarter-turn sum computes the true winding. Holomorphy on a neighborhood of the closed box and the nonzero boundary then justify the argument principle. Conjugation supplies the lower half.

The executed box script is the author's canonical source with one extra final blank line; its exact executed bytes and hash are preserved with the receipt. No floating-point root finder or unverified contour sampling is used. This checks the stated limiting-function box, not the unrestricted original theorem. No new Lean or official checker acceptance is recorded.

