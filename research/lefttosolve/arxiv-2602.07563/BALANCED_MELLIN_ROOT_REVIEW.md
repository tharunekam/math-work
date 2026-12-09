# Root review of the balanced-board Mellin theorem

The two immutable manuscripts reviewed here are:

- BALANCED_FIRST_POLE_MELLIN_LIMIT.md: 894e160c1799f57f7233c2f9b9caa9e52012c64d.
- GROWING_BALANCED_FIRST_POLE_CAP.md: bc3fc33886af1953f95eccd0fe44230168b0cabc.

I independently checked the full fixed-compact proof and the growing-parameter
addendum. Both pass as ordinary analytic proofs. They concern the actual price
sequence on equal-sided boards m=n>k, with tau=k/n in a fixed compact subset of
(0,1). The resulting sufficient half-cap is Re(1-u)>=0 and
k|1-u|<=c log log k for sufficiently large k. Its constant and threshold depend
on the chosen aspect interval. The saturated square m=n=k remains outside it.

## The physical normalization

Multiplying the original U and V rates by tau and then dividing by beta-delta
gives U rate t+e, V rate 1, marked-U factor q=beta k/(k+tau t), and the killing
term alpha e d/k, where alpha=tau^2(k+t)/(beta k). The continuous killing
term is retained; dropping it would give the wrong limiting constant.

For positive real t, the independent beta ratios of successive gamma sums give
the ordered U waiting times exactly. Conditional on x=G0/Gk, one endpoint is 1
and the other k-1 endpoints are iid uniform on [x,1]. Permuting labels preserves
the marked functional, so unordered iid endpoints with independently assigned
V clocks produce the same law. These statements use ordinary beta-gamma
factorization and normalized exponential spacings.

The exact reverse recurrence was independently compared with the physical
backward event-flow recurrence, using Gaussian-rational arithmetic. All 75
non-pole comparisons passed. Fifteen first-pole values equal one in the
normalized row. Ninety cases also verify the exact q, alpha, t and U-rate
identities. These cases include boundary half-cap directions as well as a
small rational continuation outside the physical disk. They check identities,
not analytic nonvanishing by sampling.

## Loss law and regularized continuation

Conditional on the U endpoints, d(y) has binomial law with k-e(y) trials and
success probability exp(-y). For e(y), the ordinary labels give a binomial
variable with k-1 trials; the distinguished endpoint has not expired before
the final horizon. Splitting e d/k-k p(1-p) exp(-y) as in the proof gives the
claimed mean absolute bound after conditioning, including the extra endpoint
correction. Its integrated square-root terms are O(sqrt(kx)).

For reference, the exact conditional mean of the full loss J is

    E J = ((k-1)^2/k) I1 - ((k-1)(k-2)/k) I2,
    I1 = x (T-1+x)/(1-x),
    I2 = x^2 (1/x-x-2T)/(1-x)^2,  T=log(1/x).

The independent checker derives both integrals symbolically and checks the
binomial second moment. At x=s/(k log k), this mean and the integrated
fluctuation bound give J -> s in L1. The mark and J need not be independent:
the replacement by exp(-alpha s) is justified by the Lipschitz inequality
and |q|<=1. The binomial endpoint mark then supplies exp(-tau s). Together
they give exp(-(tau/beta)s), with the true physical constant.

Near s=0, subtracting exp(-s) leaves an integrand O(s^(1/2)), uniformly on
compact parameter sets. This is integrable on Re t>-1/2 after the Mellin
factor, and all large-s tails decay at least exp(-c sqrt(s)). The defining
conditional expectation is holomorphic in bounded complex t because q and
alpha are holomorphic and the underlying real variables have a finite horizon.
Uniform domination then gives holomorphic continuation of the subtracted
integral. The reciprocal gamma factor is entire at t=0. Equality with the
physical rational function on positive real t identifies the continuation.

## The growing half-cap

The refined loss error is uniform for s<=A log log k and |t|<=log log k.
The small-s estimate retains a square-root s factor; an unweighted absolute
error would not suffice at Re t=-1/4. On the middle interval the polynomial
powers of log log k are harmless relative to a negative power of log k.

The reciprocal-gamma estimate follows from the product for
Gamma(1+Re t)/|Gamma(1+t)|. It keeps the factor 1/Gamma(1+max(Re t,0)),
which is essential for the growing positive real part. Choose the cutoff
A first, then the small constant eta in |t|<=eta log log k. The middle
integral contributes o((log k)^(-1/3)) after decreasing eta slightly. The
first tail is exponentially small in A log log k and the second has the
stronger exp(-sqrt(k)/(4 log k)) factor. Both absorb their gamma-weighted
polynomial costs. The nonzero limiting factor (tau/beta)^(-t) has a uniform
power-log lower bound, so this is a relative approximation.

In the stated half-cap, the rational map to t has real part bounded below
by -O((log log k)^2/k), and its modulus is O(log log k). The unused pivots
with d>=1 remain separated from zero. The zero-count factors cancel exactly
against H0. This establishes the natural-numerator assertion, and the
original transform assertion where the cap meets its open unit disk.

## Status

The analytic theorem and addendum have independent agent reviews as well as
this root review and the exact normalization replay. They have no Lean
formalization or official catalog verdict. The unrestricted zero-free
conjecture remains active; the result does not justify releasing its lease
or submitting a full-solution publisher manifest.
