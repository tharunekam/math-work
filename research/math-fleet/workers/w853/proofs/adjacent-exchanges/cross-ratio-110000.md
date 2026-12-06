# Every adjacent path-band exchange for n ≥ 110,000

In the untruncated path matrix \(D_{ij}=|i-j|\), exchanging any two consecutive positive distance labels strictly increases the permanent whenever \(n\ge110000\). More precisely, along the straight exchange of bands \(d,d+1\), the derivative is strictly positive at each time, simultaneously for every \(1\le d\le n-2\). The argument proves a uniform quantitative bound for middle bands as well as near and far bands. It does not establish all adjacent exchanges at the remaining finite orders. The specific exchange \(1\leftrightarrow2\) already has a separate all-orders proof.

## Minor ratios and two-hole influences

Let \(A=(D+t\Delta)/n\), where \(\Delta\) adds 1 on band \(d\) and subtracts 1 on band \(d+1\), in both orientations, \(0\le t\le1\). Use the notation \(P_r,G_r,L_r\) of the original paired-difference proof (8eb33636d9a6e1bd5e7774f009930d6020e4cf3e): \(P_r\) deletes \(r\) rows and columns, \(G_r\) bounds the ratio for one changed deleted index, and \(L_r\) bounds a cofactor sum in a fixed row/column relative to its parent. All minors here are positive since their retained order exceeds 2 and at most one entry per row/column is zero.

At \(N=110000\) the insertion and midpoint-grid estimates of that proof and its addendum (50d61b53d4be711bc3e97a8dd8cc7773a7a384e5) give
\[
 G_r\le g=31/10\ (1\le r\le240),\qquad L_r\le L=28/5\ (1\le r\le239).
\]
The estimates apply at arbitrary \(d\): a perturbed row changes by absolute sum at most \(4/n\), and its \(h\)th smallest entry is at least \(\max(0,h-2)/(2n)\). In the full two-sided list the four possibly reordered weights are two copies of \(d+t\) and two of \(d+1-t\); their larger value is at least \(d+1/2\), and indices deleted from the list only increase order statistics. Starting at deletion depth 246 bounds \(G_{246}\le10\) by insertion, with \(m=n-250\) in the lower bound \(m(m^2-1)/(24n^2)\). Successive ratio bounds at depths 245 down to 240 are \(5.25,4,3.5,3.3,3.2,3.1\). The depth-239 test with \(K=\Gamma=3.1\) repeats at every smaller depth; the \(L=5.6\) test works at all those depths. The checker supplies the exact rational tests. As before the largest single cofactor of \(P_r\) is at most \(G_{r+1}L_rP_r/(n-r)\).

Define \(E_r\) as the supremum of the absolute logarithmic cross ratio of four positive \(P_r\)'s formed by independently toggling two deleted indices, leaving all other holes fixed. The toggles may concern one row and one column, two rows or two columns. All four choices must give legal deletion sets of the same size, so choices of the same type have disjoint pairs of candidate indices. Ineligible types are omitted (two row holes require \(r\ge2\)). Trivially \(E_{239}\le2\log g<3\).

For \(2\le r\le238\) put \(p_0=gL/(N-240)\). We claim
\[
 E_r\le(12/13)E_{r+1}+2p_0/(1-p_0).
\]
Transpose if needed so the first toggle exchanges a row index, and expand the four permanents along that row. For each value \(s=0,1\) of the second toggle the ratio for the first toggle is a ratio of weighted sums of entries in two rows \(i,i'\), with the same cofactor weights \(W_{s,l}\) on their valid columns. If the second toggle is a column, restrict both sums to the intersection of the two column sets. In each sum the single removed term is a fraction at most \(p_0\) of that sum, since \(A_{i,l}\le1\) and the single-cofactor bound applies. The change in the log ratio for each \(s\) is at most \(-\log(1-p_0)\): the two individual log errors lie in the same interval of this length. For a second row toggle there is no truncation.

On the common columns the log ratios \(\log(W_{1,l}/W_{0,l})\) have oscillation at most \(E_{r+1}\), by toggling \(l\) versus another common column as the second deeper hole. Interpolate the common weights by \(W_{\theta,l}=W_{0,l}^{1-\theta}W_{1,l}^\theta\). Their maximum/minimum ratio is at most \(g\). The derivative of the log ratio of the two weighted row sums is the difference of the expectations of \(\log(W_{1,l}/W_{0,l})\) under the two probability vectors proportional to \(A_{i,l}W_{\theta,l}\) and \(A_{i',l}W_{\theta,l}\). Its absolute value is at most their total variation distance times \(E_{r+1}\).

These two vectors have common mass at least \(1/13\). In fact for two centers on \([0,1]\), the integral of the distance to the nearest center is at least \(1/8\): each Voronoi interval of length \(b\) contributes at least \(b^2/4\). The distance function is 1-Lipschitz. On the normalized grid it follows that the sum over all \(n\) sites of the minimum of the two unperturbed row entries is at least \(n/8-1/2\). The perturbations lose at most \(8/n\), and at most 240 removed columns cost at most 240. Each full row has sum at most \(n/2+4/n\). Dividing the resulting common lower sum by \(g(n/2+4/n)\) gives at least \(1/13\), checked at \(N\) and increasing thereafter. Integration in \(\theta\) and \(-\log(1-p_0)\le p_0/(1-p_0)\) prove the recursion.

Its geometric iteration gives, for \(r=2,3\),
\[
 E_r\le E:=3(12/13)^{235}+26p_0/(1-p_0)<0.0041129158.
\]
There are at least 236 steps from depth 3 to 239; using 235 is conservative.

## Approximate reflection symmetry with prescribed holes

Write \(\rho k=n-1-k\). Fix all holes of \(P_r\) except one row \(k\), allowing \(k\) and \(\rho k\) in that slot. Then
\[
 \left|\log\frac{P_r(k)}{P_r(\rho k)}\right|\le(2r-1) E_r/2 .
\]
Indeed reflect the other \(r-1\) row holes and the \(r\) column holes. This takes at most \(2r-1\) single-hole replacements, and changes the log ratio by at most \(E_r\) per replacement. The replacing row indices avoid both possible row slots: both \(k,\rho k\) were allowed, and their reflected pair is the same pair. Order the replacements using the set differences to avoid repeated holes. Centrosymmetry of \(A\) turns the final ratio into the inverse of the initial ratio. The same argument applies to a variable column. Thus a codimension-three array varying in one row and one column changes by a factor at most \(e^{5E}\) over any complete orbit of independently reflecting its two indices; for a codimension-two array with one variable slot the factor is at most \(e^{3E/2}\).

## Summing the paired Laplace differences

Let \(C_{ij}\) be the single-deletion permanent and \(F_d=\sum_{i<n-d}C_{i,i+d}\), at the current interpolation time. The derivative of \(\operatorname{per}A\) is \(2(F_d-F_{d+1})/n\). As in the original paired identity, twice the difference is the sum of two explicit endpoint minors, both \(M=C_{0,d}\), and contributions from column gaps \(j,j+1\). A left difference uses \(u=j-d\) when valid, and a right difference uses \(v=j+d+1\) when valid. All single minors are at most \(g^2 M\).

Put \(s=2d+1\). There are \(\max(n-s,0)\) interior gaps with both \(u,v\) valid. There
\[
 B_j=2(A_d-A_{d+1})Q+\sum_{k,l}D_k W_l R_{kl},
\quad D_k=A_{k,j+1}-A_{k,j},\quad W_l=A_{v,l}-A_{u,l}.
\]
Here \(Q\) removes rows \(u,v\) and columns \(j,j+1\), while \(R_{kl}\) also removes \(k,l\). The nested expansions give \(Q\le gL\,g^2M/(n-1)\) and \(S:=\sum R_{kl}\le L^2g^2M\). For a fixed column of \(R\), the fraction of its sum in a given row is at most \(p=g/(n-2)\); similarly in a fixed row for a given column.

Use \(D^0_k,W^0_l\) for the entry differences of the unperturbed normalized distances (the minors remain those of \(A(t)\)). Their magnitudes are at most \(1/n,s/n\). As functions of their site index, both are odd decreasing profiles about \(j+1/2\), with constant tails. Hence \(D^0_k+D^0_{\rho k}\) and \(W^0_l+W^0_{\rho l}\) have the same weak sign for every \(k,l\), determined by which side of the interval midpoint contains \(j+1/2\). This follows by writing each as an odd increasing function of \(j+1/2-k\) or \(j+1/2-l\).

Discard indices whose reflection is one of the deleted slots; the lost absolute mass in \(R\) is at most \(4pS\) (two rows, two columns). On each remaining complete reflection orbit replace \(R_{kl}\) by its orbit minimum. The resulting contribution is nonnegative, since it is proportional to the product of the two reflected sums just described, also for fixed points. The absolute error in the weights is at most \((e^{5E}-1)S\). Consequently the unperturbed slope product has lower bound \(-s(4p+e^{5E}-1)S/n^2\).

Both entry-difference perturbations have absolute sum at most \(8/n\). Changing the two factors in the product costs at most \([8ps+8p+64p^2]S/n^2\), using the row and column fraction bounds successively for the mixed term. The first term \(2(A_d-A_{d+1})Q\) is at least \(-2Q/n\). Since \(s\max(n-s,0)/n^2\le1/4\), the total interior loss divided by \(M\) is at most
\[
 J=g^2L^2\left[(e^{5E}-1+12p)/4+(8p+64p^2)/n\right]
       +2g^3L/(n-1).
\]

There are at most \(n\) one-sided gaps. In a left-only gap the cut is to the right of the interval midpoint and its cofactor contribution uses \(+D_k\). In a right-only gap the cut is to its left and the contribution uses \(-D_k\). To verify this directly, left gaps run from \(j=d\) to \(n-2\), right gaps from \(j=0\) to \(n-d-2\). After discarding the possible single missing mirror partner, the natural reflected slope therefore has favorable sign. With \(q=g/(n-1)\), the same one-dimensional orbit-minimum argument and the bounded perturbation give total boundary loss at most
\[
                  B=g^2L(e^{3E/2}-1+9q)
\]
in units of \(M\). Here \(q\) accounts for the missing mirror and \(8q\) for the perturbation.

Finally \(2(F_d-F_{d+1})/M\ge2-J-B\). All upper error terms decrease with \(n\). The accompanying exact-fraction calculation, using \(e^x-1\le x/(1-x)\) at \(N=110000\), gives \(J<1.610429955,\ B<0.347721844,\ J+B<1.958151798<2\). This holds uniformly over \(t,d\), proving the strict derivative and the stated permanent inequality.
