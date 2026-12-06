# Assignment dual bounds for the rows of the scaled path matrix

Let `n` be an order, `d` a positive distance, and `f` any permutation of the positive distances. Write `q=sum_d(f(d)-d)^2/n^2`. Fix a row i and an integer power p, 2 through 8. At distance d, sum over its one or two actual sites j. Enclose the two true scale products b_i b_j in site-specific intervals [u-,u+] by the calibrated natural trial at i and j, the factor 1.000001, and the given enclosure for v=b/a. Define

    g_d(y) = sum_sites max(|1-u- y|^p, |1-u+ y|^p).

This is convex on [0,1]. For any piecewise linear potential psi and any lambda≥0, the actual row's absolute p-moment in units of nB, B=J-S, is at most

    [1 + lambda q + sum_{d=1}^{n-1} sup_{|y-d/n|≤sqrt(q)}
          (g_d(y)-psi(y)+psi(d/n)-lambda(y-d/n)^2)]/n.

Indeed take y=f(d)/n in every term, and use permutation invariance of the sum of psi. The initial 1 is the diagonal. The potential may depend on the row and p. The trial from the code integrates a finite-difference site-cost slope on a grid; its choice needs no optimality or regularity premise.

Compute on the 64-bin grid. On each bin the convex site cost is bounded by the chord of its computed endpoint upper bounds. The potential is linear. The negative quadratic differs upwards from its chord by at most lambda/(4*64²). Hence the supremum on each relevant bin is bounded by the larger endpoint expression plus this error. The enlarged bin radius 27 covers both endpoints of every segment meeting |y-d/n|≤.4, including the boundaries. All input cells have q≤.16. Record upper cost to the next thousandth, upper interpolation of psi(d/n), and downward endpoint penalties. Adding gives an upper bound throughout. Choosing the smallest completed estimate over four penalties is valid for each row. The integer sums are exact in the safe-integer range; the greatest penalty numerator for 180≤n≤219 is below 2^53 even with the extra endpoint bin. Check quotient products when dividing. Reflection pairs the same row values, with unit multiplicity only for the center of an odd order. Thus both a row maximum and the mean of the certified row estimates are valid uniformly.

In particular the p=2 mean bounds tr(B²), limiting the actual signed matrix's Frobenius norm. Its p=2 maximum bounds the row square. Applying the conditional diagram bound to the actual signed chains uses this Frobenius norm and the ordinary operator norm. For the real high-degree tail, |B|=(B²)^(1/2) is itself a valid positive marginal covariance since |B|±B are positive. Its Frobenius and operator norms equal B's. If C is the older majorant with C±B positive, tr|B|≤tr C by applying these inequalities to the positive and negative spectral projections of B. These three caps suffice in the absolute Gaussian tail. No trial eigenvectors or cancellation hypotheses are needed.

For degree three the full signed contribution is -(2/3)A_3 sum B_ij³. Since every entry B_ij≤1/n, its negative part has magnitude at most (2/3)A_3 tr(B²)/n. The degree-four nonpaired term equals (3/2)A_4 [sum B_ij⁴ − sum_i(sum_j B_ij²)²]. Its negative part is at most (3/2)A_4 R_2 tr(B²)/n for R_2≥ n max_i sum_j B_ij². These exact improvements may be used in place of the positive-excess majorants at these two degrees. All higher terms retain the signed-chain estimates.
