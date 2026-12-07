# Root review of the actual 2k by 2k interior theorem

2026-12-04. Immutable sources:

- DENSE_INTERIOR_VARIANCE_TUBE.md: 29e02fa19e552911984bffb5b3890419150c4ede.
- DENSE_INTERIOR_FIXED_DISK.md: b8ca5c99336c64e607b9063956d2c9046c4c838f.

## Result and scope

There is an absolute r>0 such that the literal exponential size-k matching transform on m=n=2k is nonzero on |u-1/2|<r for every rank. The companion proof gives a true tilted variance O(k) and a width c/sqrt(k) vertical tube. The fixed disk is the stronger new conclusion. Neither manuscript proves the full physical disk at these dimensions or the unrestricted parent conjecture.

## Root audit

I read both manuscripts completely and checked their dependence on the exact reverse integral. The factor relating the physical transform to I(v), v=2u, includes v^k; this factor is nonzero throughout the chosen neighborhood. The integral has a genuinely linear complex mark, and clipping V at the cutoff retains an independent exponential excess, rather than discarding its phase.

The quantitative cube Prékopa argument is valid. Coordinate log-Lipschitz bounds survive integration over later coordinates, so every conditional density in the triangular quantile transport has dimension-independent upper and lower bounds. The diagonal transport derivative integrates to the difference of the cube widths. Cauchy-Schwarz with the conditional density lower bound gives the required squared derivative surplus. The midpoint transport stays inside the midpoint cube. Pointwise log-concavity and the triangular Jacobian identity give the expectation of the product of (1+d)/(2 sqrt(d)); Jensen then gives the sum of its logarithms. This yields curvature proportional to k, with constants uniform on the stated compact cutoff interval.

The cutoff comparison has a strict numerical margin: the upper exponent at T=16/5 is log(8.32)-3.2<-1.08, whereas the lower exponent at T=1 is at least -1. The upper exponent is decreasing beyond the right endpoint, and the left tail has a larger margin. This remains true for a sufficiently small fixed real parameter perturbation and gives exponentially small tails including the moments needed for the variance argument.

For the real Gibbs measure, changing one label changes one neighbor's log conditional density by oscillation at most T/k. The sharp elementary likelihood-ratio total-variation bound is tanh(oscillation/4), so both row and column sums are at most T/4<=4/5. The heat-bath coupling and martingale proof then give O(k) variance for bounded site-oscillation observables. The V excess decomposition gives the same order for the unbounded linear mark. Differentiating after scaling U=T s correctly cancels the constant k/T Jacobian score; the remaining score has bounded site oscillations. Its covariance with the conditional mean is O(k), making that mean O(k)-Lipschitz in T. The cutoff variance O(1/k) and exponential tails complete the total variance bound.

For the fixed-width upgrade, the important induction hypothesis includes every active subset and arbitrary real convex mixtures of each frozen site's pair fields. This family is closed under interpolating between two values of a removed site. Relative site log weights have O(delta) oscillation, and pair perturbations O(delta/k). The complex expectation comparison uses Grüss only on a real reference observable; projecting the complex covariance and applying the two real bounded-variance inequalities gives the required factor eta/4. Thus the contraction constant really is T/4, not a larger total-variation estimate that would exceed one.

The relative log partition of a smaller system can be chosen by analytic continuation from its positive reference value. Nonvanishing on the parameter neighborhood makes this branch consistent along the real frozen-field interpolation; no phase bound on an unnormalized whole partition is assumed. The induction controls the oscillation of the new marginal log likelihood, which gives its nonzero normalizer and bounded variation. The same result for conditional smaller systems gives the two-site variation bound needed for differentiating the full log partition.

All spin coordinates are fixed after scaling and clipping. The continuous prior and the atom have analytic weights in T and v near the compact reference interval, including the atom's factor 1/v. Consequently first log derivatives are O(k); Cauchy estimates give uniform higher derivatives of p_k=log Z/k-T. The local logarithms glue on a thin simply connected neighborhood of the real interval.

The real strong-concavity maximum stays away from both endpoints by the cutoff comparison. Uniform analytic derivative bounds yield a unique perturbed saddle with nonzero curvature. Its horizontal contour has Gaussian decay, while the connectors and real complements retain a strict fixed exponent loss. A fixed small parameter radius, chosen before k, makes those losses uniform. The Gaussian leading factor is bounded away from zero and dominates every discarded contour piece for large k. The finitely many remaining ranks are covered by positivity and analyticity at the center, followed by a finite shrinkage of the radius.

Verdict: PASS as an ordinary mathematical theorem. An independent reviewer also passed the real transport, complex contraction, and saddle steps. No Lean compilation or official checker acceptance is asserted for these analytic manuscripts. The original target remains IN_PROGRESS.

