# Root review: positive square radius at macroscopic scale

Source SQUARE_POSITIVE_MACROSCOPIC_VARIANCE_TUBE.md, bb3829b0d1d1d0f244f7d50f1530c159bfb72266. Root independently derived the clipped-age probability law from the finite Poisson product and read the complete variance proof.

At lambda=1/k² the rate splits into (lambda-1/k²) times the hazard slope minus 1/k. The factor exp(T_j/k) and an independent rate-1/k backward age recover the product exactly, including its zero atom. The exponential tilt changes the independent spacings from rate one to i/k; division by k gives rate-i spacings and rate-one ages. The normalization cancels k^(k-1)/(k-1)!, leaving the stated positive law and physical Jacobian (1-x)^(-(2k-1)).

Each L_j is a positive sum of positive parts of affine expressions and is increasing in each gap. The nonnegative tilt parameter makes the marginal gap potential convex by Prékopa and increasing by pointwise monotonicity. Increasing observables are dominated by their original product-law expectations through association with the decreasing tilt. The log-coordinate Brascamp–Lieb bound has diagonal inverse E_i/i. The local Lipschitz and finite-energy extensions follow by smoothing on gap coordinates, the exponentially controlled upper tails, and the logarithmically slow zero-face cutoffs in the manuscript.

For the derivative of the conditional mean, only r<=i appears and the slope increments telescope to d_i. The covariance correction is bounded in absolute value by A_j d_i. Summing gives i(1+theta bar A_i). Root checked the two harmonic-square sums (5k and 10k), the third-moment Hölder bound and total conditional/marginal variance bound. On passing to the physical scalar, the theta-double-derivative times the tilted mean has a negative sign and may be dropped for the upper bound. The centered characteristic function has strictly positive real part at the included boundary 1/(11 sqrt k), since 202/(2*121)<1.

Verdict: PASS as ordinary mathematics for every 0<=Re u<1 and the displayed rank-dependent widths. It makes no unrestricted-disk or official Lean claim.
