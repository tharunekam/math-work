# Checking the centered cost and angular zero budget

I checked the [centered-moment proof](../uniform-complex-tilt.md) and
the [aggregate zero bound](../unit-disk-zero-mass.md) for the normalized
cost \(Y=mnC/k\). These are analytic results; neither asserts that every
individual numerator zero is outside the conjectured unit disk.

For the centered-moment argument, the continuation of a single tagged particle
to stage \(j\) has probability \((m-j+1)/(m-i+1)\), so its average reward
there is \(w_j/(m-i+1)\). This explains the denominator in the potential,
including the probability of surviving the terminal finite horizon.
At that horizon there is no new birth. The payoff difference between the
two choices is still \(A_i-q(A_i-A_{i+1})\). A death can be charged to a
distinct birth at an earlier or equal stage; hence the sum of squared
logarithmic ranges is at most \(10k\) along *each* sample path. The compensated
exponential supermartingale can therefore be stopped at its bounded event
count, without replacing a random compensator by its expectation.

When \(1\le m-k<k\), the cutoff is the \(g\)-th ascending order statistic,
not the \(k\)-th ascending one: its law is \({\rm Beta}(g,k)\). Conditional
mixing of independent survivor indicators over the unordered independent
uniform positions gives the advertised binomial law for their sum. For
the midpoint argument, the derivative of the symmetrized potential in the
absolute difference is at least \(Db/2\); the reference density is thus
the absolute value of a centered normal of variance \(2/D\). Applying the
pointwise conditional Bernoulli and Gamma estimates sequentially respects
their dependence. Cauchy–Schwarz at \(2t,-2w_kt\) fits the stated absolute
neighborhood since \(w_k<2\).

The tail extension at negative \(t\) uses \(Y\ge0\) and \(EY\le2k\);
the positive side uses only the uncentered Gamma bound. For complex \(z\),
the true centered transform is bounded by its value at \(\Re z\), so the
real estimate really supplies a Cauchy-circle majorant. The two Taylor
polynomials agree through the claimed growing order (see the
[independent earlier check](CENTRAL_STRIP_REVIEW.md)). The error majorant
is smaller than the uniform lower bound for the approximating exponential.
The resulting disk is \(c\sqrt{\log k/(k\log\log k)}\) for all sufficiently
large \(k\) and all board dimensions. No effective best constant or unit-disk
conclusion is inferred.

For the separate Jensen estimate, the maximum number of **positive** rewards
is \(2k-1\): when all \(k\) births have died before the last finite horizon,
that last horizon carries zero reward. Conditional path probabilities sum to
one, so the same angular upper envelope holds after taking the mixture.
The right semicircle integral of \(-\log|\sin\theta|\) is \(\pi\log 2\).
Jensen at radii below one, followed by a limit, gives precisely
\(\sum_{|\zeta|<1}\log(1/|\zeta|)\le (2k-1)\log(2)/2\),
including multiplicities. For the reciprocal eigenvalues, the open-set
Portmanteau inequality gives zero limiting mass outside each radius \(1+\epsilon\).
This is compatible with a finite number of outliers and does not exclude them.

Reviewed manuscript SHA-256 values: centered moment
`c9a081a8c78b95912b4006342aa4f8412c350fcce712c17d06a57b8faee69c62`;
Jensen `e6361a2c4dcd8b31abe9459cf3cb244c03a972638710a9d72c6ed077e9335aa5`.
