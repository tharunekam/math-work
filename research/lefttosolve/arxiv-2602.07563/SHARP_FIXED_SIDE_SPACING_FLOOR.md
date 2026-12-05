# An optimal finite-board variance bound from the ordered row minima

Write \(Y=(mn/k)C\) for the normalized optimum. Put \(r=\min(m,n)\), and let \(E_j\) be independent unit exponentials. Define
\[
 h_j=\frac{r(k-j+1)}{k(r-j+1)},\qquad B_r=\sum_{j=1}^k h_jE_j .
\]
Then \(B_r-\mathbb EB_r\) is below \(Y-\mathbb EY\) in convex order. In particular
\[
 \operatorname{Var}(Y)\ge \sum_{j=1}^k h_j^2 .
\]
For each fixed pair \(k,r\) this last expression is the infimum over the other dimension \(n\ge r\), attained in the limit \(n\to\infty\). At \(k=r\) the bound is \(k\), and letting \(r\to\infty\) at fixed \(k\) yields \((k+1)(2k+1)/(6k)\). For \(k\ge2\) the finite-board inequality is strict. The fixed-rank variance limits were obtained by Alm and Sorkin, Theorem 25. Here the row-minimum comparator yields an inequality on every finite board for all centered convex tests. [Alm and Sorkin, *Exact Expectations and Distributions for the Random Assignment Problem*](https://doi.org/10.1017/S0963548302005114)

Transpose to \(m=r\le n\). In each row its minimum is exponential of rate \(n\). It is independent of the location of the minimum and of all overshoots above that minimum, since the minimum location is uniform and the other overshoots are independent unit exponentials by memorylessness. The rows are independent. Condition on the array of overshoots (including the zero locations), and on the relative permutation of the row minima. The successive spacings of the ordered row minima are independent and have rates \(n(r-j+1)\). This law is the same under every conditioning under consideration.

Each candidate matching selects \(k\) distinct rows. For spacing \(j\) of the row minima, its cost coefficient is therefore at least \((k-j+1)_+\). Subtracting that baseline from every candidate leaves a minimum of functions increasing in all spacings; the other terms are fixed edge overshoots. The subtracted baseline, after normalization, has exactly the law \(B_r\). The residual \(R=Y-B_r\) is increasing in the spacings conditionally on the overshoots and the row permutation. Conditional positive association and the supporting-line argument in [the global-spacing proof](SHARP_GLOBAL_SPACING_VARIANCE_FLOOR.md) give the centered convex-order comparison. The row orientations put the smaller dimension in the numerator of \(r/(r-j+1)\), which makes this choice of orientation strongest. The rank-\(k\) least rows have pairwise distinct winning columns with positive probability and a collision with positive probability if \(k\ge2\). Ties in row minima have probability zero. Thus \(R=0\) and \(R>0\) each have positive probability and \(\operatorname{Var}(Y)>\operatorname{Var}(B_r)\).

For sharpness use the same pointwise greedy majorant as in the global-spacing proof. Its independent exponential scales are \(g_j=h_j\,n/(n-j+1)\). As \(n\to\infty\) at fixed \(r,k\), both its mean and its raw second moment converge to those of \(B_r\). Squeezing the corresponding two raw moments of \(Y\) gives the exact variance limit and proves the infimum assertion. This supplies a direct proof of the limit, with Alm and Sorkin's earlier asymptotics credited above. Wästlund also gives a finite-sum expression for the second moment in all dimensions in Theorem 6.1 of *A simple proof of the Parisi and Coppersmith–Sorkin formulas for the random assignment problem*.
