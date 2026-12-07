# A switching estimate on all real path-band permutahedron minors

For \(a\) in the real convex hull of the permutations of \(1,\ldots,n-1\), form \(A_{ij}=a_{|i-j|}\) off the diagonal and \(A_{ii}=0\). Consider any size-\(s\) square submatrix \(B\) formed by independently choosing row and column subsets. For one retained row \(i\) and column \(j\) write \(P=\operatorname{per}B\) and \(Q=\operatorname{per}B_{\hat i,\hat j}\). Put \(m=s-1,\ \ell_k=\lfloor k/2\rfloor,\ W_m=\sum_{k=1}^m\ell_k\ell_{m+1-k}\). Then
\[
 P\ \ge \left(A_{ij}+{W_{s-1}\over n-1}\right)Q,\qquad
 W_m\ge{m(m-1)(m-2)\over24}.
\tag{1}
\]
All entries of the minor and its own diagonal positions may have been retained or deleted arbitrarily. Thus for any actual edge with \(P>0\) its inclusion probability in the weighted matching is at most \(A_{ij}/(A_{ij}+W_m/(n-1))\) whenever the denominator is positive. For \(W_m>0\) one also has \(Q/P\le K_s=(n-1)/W_m\), including the case \(A_{ij}=0\).

For every row or column of a band-permutation vertex, the sum on any specified \(r\) positions is at least \(\sum_{k\le r}\ell_k\): one zero and at most two entries of each positive integer. Linearity passes the same subset lower bounds to every real convex mixture and every sublist. Take a positive matching \(\sigma\) of the smaller minor with the distinguished row and column removed. Set \(x_t=A_{i,\sigma(t)},\ y_t=A_{t,j}\) on its \(m\) rows. Reverse rearrangement gives \(\sum_t x_t y_t\ge\sum x^\uparrow_k y^\downarrow_k\). By Abel summation against nonnegative decreasing \(y^\downarrow\), the subset bounds on \(x\) give a further lower bound \(\sum\ell_k y^\downarrow_k\). Reversing the index and using the bounds on \(y\) against \(\ell_{m+1-k}\) gives \(W_m\). The displayed polynomial lower bound follows from \(\ell_k\ge(k-1)/2\) and summing the product.

Inserting the edge \(i\to j\) directly multiplies the old weight by \(A_{ij}\). Alternatively select \(t\), replace \(t\to\sigma(t)\) by \(i\to\sigma(t),\,t\to j\). The multiplier is \(x_t y_t/A_{t,\sigma(t)}\ge x_t y_t/(n-1)\). Positive outputs from all these alternative insertions uniquely specify \(\sigma,t\): \(t\) is the new preimage of \(j\) and the new image of \(i\) restores the old image of \(t\). The direct and alternative images are disjoint. Summing proves (1).

For comparison of a deleted column \(v\) with another column \(w\), with arbitrary other fixed row/column deletions, the common Laplace subminors \(Q_t\) give exactly
\[
 P_{\hat w}-P_{\hat v}=\sum_t(A_{tv}-A_{tw})Q_t .
\]
Here \(Q_t\) deletes both columns and one additional row \(t\). Therefore \(P_{\hat w}/P_{\hat v}-1\le K_s\sum_t(A_{tv}-A_{tw})_+\) for \(W_{s-1}>0\) and positive denominator; the reversed and transposed inequalities also follow. This additive estimate applies even if a changed column label also belongs to the fixed row-deletion set. The natural integer scale fixes the constants, and global positive scaling changes both sides of (1) homogeneously when its multiplier is included.

Earlier W853 insertion estimates for a restricted two-band update appear in ad0e3bbbddb7450e94b689232674e43691e3f18a. Here the subset-sum and reverse-rearrangement argument includes all convex mixtures of all permutations. The separate paper applies (1) to the full real band problem.
