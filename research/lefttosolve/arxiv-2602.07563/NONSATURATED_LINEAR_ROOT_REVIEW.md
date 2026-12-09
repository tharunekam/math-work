# Root audit of the nonsaturated linear full-disk theorem

## Result and proof versions

I independently read the seven source versions listed in NONSATURATED_LINEAR_REPLAY.json,
including the positive-gap immigration prerequisite, the separated-side theorem, the
balanced conditional kernel and saddle, and the variable-V-rate generalization. The
ordinary arguments pass in these versions.

For each fixed epsilon>0, there exists C_epsilon such that the physical transform is
nonzero on the entire normalized disk for

    m >= n >= (1+epsilon) k,   m >= C_epsilon k,   k >= 2.

There is no upper bound on n/k and no required difference between m and n. The equal-side
corollary gives m=n>=Ck with an absolute existence constant. None of these assertions
specifies a numerical constant, covers the unrestricted saturated square, or constitutes
a Lean or official-catalog verdict.

## Positive-gap prerequisite and separated boards

The finite and infinite U birth chains each visit a count at most once. After isolating
the first waiting time, the product of imaginary-rate costs is bounded by exp(CK);
it is not paid repeatedly in elapsed time. The real comparison mean grows as exp(Bt),
while the independent V survival decays at the strictly larger rate B+eta. This gives
the genuine finite-process tail bound, including histories with no first jump.

The immigration history sum retains the survival after the last birth. Its ordered
integral is exactly the binomial series in the manuscript, giving exp(A L_T). The
infinite-time integral defining L converges by the positive eta gap. On the finite
time interval the jump-rate and holding-rate comparison, the complex V likelihood
second moment, and the correlated empirical loss estimates all have the displayed
uniform errors. With T proportional to log k and M=k^(1/4), they tend to zero at a
power rate after exp(C|A|). The bounded real L and a sufficiently small logarithmic
window give the nonzero limiting profile. At A=0 only the empty U history remains.

In the separated-side argument the insertion tail retains exponent 1+Delta/beta.
Its sum costs 1+beta/Delta, and tau beta/Delta=beta n/(m-n). The retained harmonic
loss from delta has a bounded total, even when n/k is unbounded. Outside the fixed
pole cap, the degree-one recursion has uniformly bounded forcing and grows at most
linearly in its stage. Thus the unwanted log k in the previous crude bound is absent.

## Complex label integral and balanced saddle

The contour coordinates give measures of mass one and bounded total variation.
The two directed pair losses are mutually exclusive. Consequently each edge can
be bounded by a first-moment quantity at either endpoint, and a tree can charge each
non-root vertex once. Retaining one edge before integration supplies the exponentially
rare factor (1+|y|) exp(-Re y). The Kruskal interval partition of connected graphs
is valid for complex edge weights with |1+f|<=1. Summing it and applying site deletion
produces the stated analytic logarithm without discarding the true pair price.

The endpoint y=0 in the contour deformation is regular: multiply out the ordinary
density denominators in G, and replace each V coordinate above 1 by its infinity
atom of mass exp(-y). All remaining integrals are over compact coordinates. This
also provides a direct endpoint justification independently of the sector estimates.

For the saddle, the exact physical disk maps to
Re t>-(1+tau)|t|^2/(2k). The fixed-point disk for
y=log(k/t)+log(D-D') has an absolute radius; the derivative is O(1/Re y).
The contour stays inside the smaller analytic sector. A fixed outgoing ray at
angle -pi/4 supplies continuation when Re t is slightly negative.

The outgoing trigonometric estimate holds through x=2 because the largest argument
theta/2+2 tan(theta/2) remains below pi. The incoming contour becomes horizontal
between x=1.5 and x=2; on that portion the exponential's complex phase cancels.
The true/reference increment difference has both zero value and zero derivative
at the saddle, so its local error is quadratic rather than linear. The real initial
segment and connector are negligible by k exp(-Y/2)>>|t|Y. Both sides of the saddle
are one common straight line. Its nonzero Gaussian contribution is comparable to
|t|^(-1/2), while the integrated absolute error is O(|t|^(-1)). These inequalities
supply a uniform nonvanishing conclusion, not only a formal saddle expansion.

The bounded-t normalization P=1+(tau/beta) log k is uniform as tau tends to zero.
If tau vanishes, the genuine continuous loss costs at most O(tau), and the beta
cutoff together with the exact binomial mark still tends to exp(-s). The subtraction
at s=0 keeps a factor s(1+|log s|), so Mellin continuation through t=0 is justified.

## Unequal sides and the closing-gap transition

After the general normalization, V has the exact complex hazard
chi=1+(Delta/beta)(1+t/k), and the pair price is
alpha=tau(1-beta)(1+t/k)/beta. These were independently compared to the physical
event-flow recurrence in the accompanying exact checker.

The retained root edge now has the factor 1/(1+g0|y|). The function
B_g(y)=(1-exp(-g y))/g, with its continuous value y at g=0, has positive real part
and modulus comparable to |y|/(1+g0|y|) on the smaller sector. Its monotonicity and
doubling comparisons fund all the saddle ratios used in the balanced proof.
The real initial segment has an additional complex-likelihood factor bounded by
exp(C g0^2 |t|^2/k); its exponent is O(|t|), and is absorbed by the existing strict
contour loss. No positive probability law is assigned to a complex V rate.

For bounded t and a positive limiting g0, the near-balance restriction bounds tau
below, B in a compact positive interval, and the relative side gap away from zero.
The already checked immigration theorem therefore applies.

When g0 tends to zero, the exact complex V law has mean-one likelihood and
second moment 1+O(1/k) relative to rate 1+g0. At positive limiting tau, the scale
P=1+(tau+alpha0)b0(log k) tends to infinity, so the empirical loss concentrates.
At vanishing tau, alpha0/tau tends to zero and that loss may be omitted with a
vanishing error. In both cases the mark plus cutoff tends to exp(-s).
For small-s domination the losses are multiplied by |1-q| and |alpha|, each O(tau),
before bounding their raw expectations. Subtracting the original unit complex
mass avoids an s-independent likelihood error. This yields the required integrable
bound and validates the compactness argument over all possible parameter subsequences.

## Exact replay, finite ranks, and status

The separate variable-rate checker passed 162 parameter normalizations, 135 comparisons
to an independently evaluated physical recurrence, and 27 first-pole values using
exact Gaussian-rational arithmetic. It imports only the physical recurrence from
the already merged balanced checker. It checks the unequal-side hazard and genuine
price normalization; it is not a finite-sample proof of nonvanishing.

The finite-rank closing step can use the already Lean-verified theorem in
THREE_HALVES_LEAN.md: if the analytic proof leaves k<K0, an increased linear
constant C>=18000 sqrt(K0) ensures m>=18000 k^(3/2) there. Thus this package does
not need to rely on the unlinked older quadratic bound for its finite exception.

The theorem and its prerequisites have independent author-separated reviews.
The root retains the full target lease and records this as completed ordinary
research awaiting formalization, with the original all-dimension conjecture open.
