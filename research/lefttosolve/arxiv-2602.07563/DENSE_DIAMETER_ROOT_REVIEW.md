# Root review: a uniform neighborhood of the real diameter on 2k by 2k

2026-12-04. Read in full:

- DENSE_POSITIVE_REAL_EXTENSIONS.md, baf5c27facfa4687d0d216f77de4fe10b02ddcf4.
- DENSE_INTERIOR_CONNECTED_TUBE.md, 3f216b786611aa00e2d9a74a39d7c1e145516dab.
- DENSE_NEGATIVE_REAL_TUBE.md, efbc5a810bd525ff846aa1b4184178cf853e0a4f.
- Exact middle-interval comparison script, 02b0245982bced64eb76d53362ddf9d4f3ef669a.

These ordinary arguments, together with the already reviewed origin and first-pole neighborhoods, give an absolute-width neighborhood inside the physical disk of its entire real diameter on m=n=2k, uniformly in k. They do not cover all nonreal points of the unit disk.

For the low positive interval, the normalized one-label lower mass at cutoff one is at least 1-exp(-1). The uniform upper mass T+T^2/2 at cutoff 3.99 has exponent below -1.50, below the lower reference exponent (greater than -1.46). This leaves a strict tail margin while T/4 remains less than one. Real positive references tending to zero are completed using the existing origin disk; a complex radius independent of a reference arbitrarily close to zero is not assumed from the singular V normalization.

For the high positive interval, the original half-line representation preserves log-concavity and monotonicity under arbitrary real frozen field mixtures. The marginal gap T-U and min(U,V) have log-concave survivals and means at most 1/(v-1). Submultiplicativity of a log-concave survival normalized at zero gives second moment at most twice the square of the first, hence standard deviation at most the mean. Each changed pair field is a sum of two one-variable 1-Lipschitz functions with coefficient 1/(2k), so its standard deviation is at most 1/[k(v-1)]. The sharpened real covariance bound therefore contracts at 1/[2(v-1)]<1. This works at arbitrarily large real cutoffs; the constants for parameter perturbations are taken only after localizing to a compact cutoff interval. Exponential tails hold for each v<2 since their ultimate exponent is -(2-v)T+O(1). The first-pole cap closes that endpoint inside the physical disk.

For the middle interval, I checked the exact exponential formula for both one-label masses and their monotonicity in v. Root reran all four rational endpoint comparisons, the small-cutoff inequality and the upper-tail derivative bound with exit status zero. The order-60 Taylor interval has a valid absolute geometric remainder even for negative arguments. The hazard comparison at cutoff 3.9 and its derivative propagation control the full tail, not just a sampled endpoint. The conditional contraction constant is at most 39/40, and the already audited complex site induction and scalar saddle then apply uniformly. The finite-rank adjustment follows from positivity along a compact real interval.

For the negative interval, telescoping the conditional lifetime transform gives positive interval activities at each negative real reference. The horizon substitution makes the pair interaction exactly parameter-independent. The recursive family includes arbitrary nonnegative frozen horizon values, which cancel from the relative local log fields. A real active horizon marginal remains a positive mixture of exponentials of rates at least q_l. Its variance is at most q_l^(-2), since E X^2<=2 E X/q_l. For a relative complex p-Lipschitz log likelihood, the independent-copy covariance formula gives the sharp p Var(X) leading bound; the exponential remainder costs O(p^2/q_l^3). This validates the unbounded-spin response estimate.

The two induction budgets use only smaller-system marginals. Label comparisons sum the response of horizons l>=i; differentiating one horizon uses at most l interval indicators and the real oscillation covariance constant 1/4. The log branch is continued from the positive reference consistently along boundary interpolations. Integrating the new marginal then gives nonvanishing, for the bounded label and unbounded horizon cases separately.

Root independently checked the displayed partial fraction identity and integral for the worst feedback sum. The inequality log(2)>2/3 gives a strict bound below 7/2, leaving the stated 3.6 finite-rank budget after convergence of the Riemann sums. The choices p_l=2C delta q_l+1.02 l eta/4 close both budgets with slack. Existing origin nonvanishing handles zero, and a compact negative subinterval admits a finite cover, followed by the finite-rank continuity adjustment.

Verdict: PASS, with two independent cross-reviews on the middle and negative pieces. No new Lean theorem, official checker acceptance, or complete parent solution is asserted.

