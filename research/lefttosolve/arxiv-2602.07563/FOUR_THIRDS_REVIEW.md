# Independent review of the four-thirds full-disk theorem

The root and a separate worker independently reviewed [FOUR_THIRDS_FULL_DISK.md](FOUR_THIRDS_FULL_DISK.md). It proves a sufficient full-disk dimension scale
m >= C beta^(-1/3) k^(4/3) log^(4/3)(2k), where m>=n>k>=2 and beta=(n-k)/n. The absolute constant is an existence constant assembled from the uniform bounds, not a claimed numeric threshold. The unrestricted all-board theorem remains open. No Lean verdict accompanies this result.

## Formal hierarchy

The binomial normalization and the rescaling by m give the stated finite differential equation. Taking formal logarithms is valid because the constant coefficient is one; analytic convergence of those row logarithms is not assumed. At the top degree, the old logarithm coefficient vanishes from the linear part because its multiplier is 1-d/j. The nonlinear coefficient at degree d only uses lower positive degrees. Thus every required physical pivot has d<=j, including the first newly born row degree.

The root's [independent exact replay](FOUR_THIRDS_REPLAY.json) reconstructs the formal logarithms from the physical recurrence, retaining the old top-degree coefficient before testing its cancellation. It verifies 720 coefficient identities, including 210 top-degree cancellations. It separately checks 720 physical pivot inequalities, 210 difference-of-squares inequalities, and 90 full terminal partition identities against backward physical transforms. The [standalone checker](check_four_thirds_log_hierarchy.mjs) uses exact Gaussian rationals. These are algebra checks, not the proof of universal estimates.

## Complementary kernel bounds

The ratio comparison uses m>=n, giving the needed ordering of the real scale in each denominator. At u=-1 the nonnegative G terms increase with the stage, and their explicit upper bound gives the contraction of B. The degree-one comparison divides G only at indices at least two and only at |u|<1, so no zero factor is lost.

The estimate for T/|G_1| follows from both of its displayed bounds; their minimum is at most a universal constant divided by 1+|G_1|. The surplus lower bound for |G_1| reduces the sum to two harmonic sums and their endpoints.

For the degree-preserving comparison, both coefficients in G=p+t(1-u) are nonnegative, t increases, and the drop in p is at most 15/29. Modulus is monotone in those two coefficients because Re(1-u)>0. This proves the stated difference-of-squares estimate. The early interval d<=j<=2d is handled directly before dividing by G; later the product telescope and Cauchy–Schwarz bound its source sum. Intersecting the two estimates gives the exponent one third, with no dependence of its constants on beta.

The cited [degree-one increment proof](uniform-log-rectangle.md) has exactly the needed ordering and theta hypotheses. Its normalized variable satisfies m q_{j,1}=k r_j. This gives the bounded first coefficients of both X and the old logarithmic derivative, including their cancellation as a price pivot becomes small.

## Nonlinear majorant and terminal sum

The scalar majorant has nonnegative coefficients and stays below 1/(4B) at t=1/(8AB) under iteration. This proves its convergence and coefficient bound without requiring the row logarithms to converge at that argument.

At the terminal row, activities are fixed once from that row's finite logarithm. They are then used unchanged on every smaller label set during the deletion induction. The exponential formula on each occupied union gives exactly the complete sum over deaths. No conditional cutoff stability or compatibility of physical rows at different sizes is assumed.

The falling-factorial estimate bounds the removal sum by one half of a geometric series with ratio at most one quarter. Each deletion ratio is consequently within one sixth of one, closing the nonvanishing induction with margin. The remaining physical no-death factor is nonzero on the original open disk.

## Scope

This proves radius one on the stated unbounded family. The coefficient beta^(-1/3) matters near short-side saturation; the theorem is not a uniform replacement of the earlier three-halves bound in every parameter regime. Its proof and exact checker are research sources and do not create official_checked or publisher-ready status for the parent.
