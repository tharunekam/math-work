# The natural path minimizes the permanent on the real band permutahedron in large orders

Let \(n\ge10^{60}\), \(D_{ij}=|i-j|\), \(0\le i,j<n\). Let \(a=(a_1,\ldots,a_{n-1})\) be any point of the ordinary real convex hull of the permutations of \((1,\ldots,n-1)\), and put \(a_0=0\). Then
\[
 \operatorname{per}(a_{|i-j|})>\operatorname{per}D
\]
unless \(a_d=d\) for all \(d\). Every nonconstant straight ray from the natural point has strictly positive permanent derivative throughout its part with energy \(E\le68n^2\); this includes the initial right derivative. A fixed absolute multiple \(Cn^2\) can replace \(68n^2\) in the radial assertion for sufficiently large \(n\) depending on \(C\). The result concerns a continuous feasible set. The cutoff here adds no integer orders to the W853 integer certificates.

The proof uses the natural scaling bounds already proved in W853's scaled adjacent-exchange paper (ad0e3bbbddb7450e94b689232674e43691e3f18a) and the capacity and Gaussian estimates of its global restriction (24841e113e05d75ab76de6ba4c3bafdca050aaf8, bilinear rearrangement 11dcecd14f09ce367a9da4f6e8fcc55aea772433). Its additional ingredients are cut crossing estimates for real bands, an Abel bound for the scaled row defects and averaging the deleted entry errors with the original prefix sums. The separate switching note proves the deletion estimate below for general real permutahedron profiles.

## Cut and defect estimates

Write \(\delta_d=a_d-d,\ P_k=\sum_{d\le k}\delta_d,\ E=2\sum_{k=1}^{n-2}P_k=-2\sum_dd\delta_d,\ S=\sum|\delta_d|\). All \(P_k\ge0\), and \(P_{n-1}=0\). On a permutation \(f\), \(E=\sum(f(d)-d)^2\). Thus for a convex mixture \(\sum\delta_d^2\le E,\ S\le\sqrt{nE}\), and \(E=0\) implies \(a=D\) in band coordinates.

At the cut \(k\), suppose \(m\) labels move from each side to the other in a vertex permutation. The distinct right destinations of the left-to-right movements have distances to the cut at least \(1,\ldots,m\) after sorting, so \(m^3/3\le E\). Moreover \(P_k\) is the sum of destination distances to \(k\) for movements in both directions, using zero distance for destination \(k\). This follows by subtracting the missing left labels from the incoming right labels in the first \(k\) positions. Every distance is at most its displacement magnitude. Hence \(P_k\le\sqrt{2mE}\le2E^{2/3}\). Concavity of the two-thirds power and affinity of \(E,P_k\) prove the same inequality on the entire hull. Set \(P_*=\max_kP_k\).

Normalize the natural symmetric Sinkhorn scale by calling it \(u_i\) with \(B^0_{ij}=u_i u_j |i-j|/n\) of row sum \(n\). The cited natural bounds at \(n\ge1000\) imply \(1\le u_i\le3,\ n|u_{i+1}-u_i|\le5\), and row overlap \(\sum_k\min(B^0_{ik},B^0_{jk})\ge.38n\). The scale is symmetric and unimodal by convexity of its reciprocal. Extended by zero off the interval, its total variation is at most 6. Put \(B_{ij}=u_i u_j a_{|i-j|}/n\), of row sum \(n+h_j\) and maximum entry at most 9. Its row perturbation has absolute sum at most \(18S/n\). Directly
\[
 h_j=(u_j/n)\sum_d\delta_d(u_{j-d}+u_{j+d}).
\]
Abel summation on each shifted scale gives \(h=\max|h_j|\le36P_*/n\). On the finite grid \(\sum_j|h_{j+1}-h_j|\le72S/n\): each of the two products \(u_j u_{j\pm d}\) has total variation at most \(3\cdot6+3\cdot6\).

From now on \(E\le68n^2\). The estimates give \(S\le9 n^{3/2}\), \(P_*\le34n^{4/3}\), \(h\le1224n^{1/3}\), and total variation of \(h_j\) at most \(648\sqrt n\).

## Approximately constant cofactors

Let \(g_r\) bound all ratios between two \(B\)-minors with \(r\) rows and \(r\) columns deleted, exchanging a single deletion in the same axis. The retained order is more than 2 at every depth below, so the single missing diagonal edge per site permits a positive perfect matching (Hall). Take \(R=\lceil40\log n\rceil+3\). We first have \(g_R\le1000\). The switching note gives that deleting one further row and column from any unscaled minor of retained order \(s=n-R\) costs a factor at most
\[
 K_s\le {24(n-1)\over(s-1)(s-2)(s-3)}\le250/n^2.
\]
The Laplace sums for a changed row have the same minor array. Their positive difference is at most \(n^2 K_s\) times the former sum, by the entry bound \(n-1\). Changing the scaled hole adds at most a factor 3. This proves the initialization, also for columns.

For \(r<R\) the common retained columns delete at most \(9r\) of either full row sum. The normalized truncated-row distributions have overlap at least \((.38n-36S/n-9r)/(n+h)\ge.3\), by the row perturbation bound. Their raw sums have ratio at most \(U=(n+h)/(n-h-9R)\), with \(U-1\le5000n^{-2/3}\), since \(R\le n^{1/3}\). For cofactor weights scaled into \([1,g_{r+1}]\), the two normalized expectations differ by at most \(.7(g_{r+1}-1)\), and their denominator is at least 1. Expanding on the changed row therefore permits
\[
 g_r-1\le5000n^{-2/3}+.8(g_{r+1}-1).
\]
It follows that \(g_1-1,g_2-1\le25001n^{-2/3}\). Indeed \(.8^{40\log n}\le n^{-8}\). Choices of \(g_r\) are upper bounds at least 1 throughout.

## Averaging the individual gradient errors

Let \(c_{ij}\) denote the \(B\)-cofactor, \(z=\min c_{ij}>0\). Then \(1\le c_{ij}/z\le g_1^2\). Apart from a common positive multiplier the upper band gradient is \(F_d=\sum_{i<n-d}u_i u_{i+d}c_{i,i+d}\). The natural convolution satisfies
\[
 \sum_{i<n-d}u_i u_{i+d}-\sum_{i<n-d-1}u_i u_{i+d+1}\ \ge u_0^2\ge1.
\]
Indeed its central superlevel intervals are nested and symmetric. The cardinality of the overlap of either two such intervals is nonincreasing under positive integer shifts, and the pair of whole intervals at levels below \(u_0\) loses one position at each shift. First comparing at identical \(c_{i,i+d}\) and then charging the effect of distinct cofactors, the lower bound is \(z[1-9(g_1^2-1)]\) before that charge: potentially negative increments of \(u_{i+d}-u_{i+d+1}\) have total magnitude at most 3, and \(u_i\le3\). The unmatched endpoint is positive.

For \(j=i+d\) write \(\beta_{ij}=|B_{i,j+1}-B_{ij}|\), \(b_d=|\delta_d|+|\delta_{d+1}|\). Then \(\beta_{ij}\le(24+9b_d)/n\), and the entire column difference has absolute sum at most \(W=350\sqrt n\). For the latter, the natural per-site difference is at most \(24/n\); add the two column perturbation sums \(36S/n\). In the two Laplace sums for \(c_{ij},c_{i,j+1}\), the cofactor weights on rows \(k\ne i\) can be normalized into \([1,g_2]\). Center at \((g_2+1)/2\); the raw difference of those truncated column sums is bounded in absolute value by \(|h_{j+1}-h_j|+\beta_{ij}\). The raw former sum is at least \(n-h-9\). Consequently
\[
 {|c_{ij}-c_{i,j+1}|\over c_{ij}}\le
 { (g_2+1)(|h_{j+1}-h_j|+\beta_{ij})+(g_2-1)W\over2(n-h-9)}.
\]
Summing the distinct-cofactor charge with \(u_i u_{j+1}\le9\), and using \(g_1^2\le2,\ g_2+1\le3,\ n-h-9\ge n/2\), proves
\[
 {F_d-F_{d+1}\over z}\ge1-
 9(g_1^2-1)-
 {18\over n}\big[3(648\sqrt n+24+9 b_d)+25001n^{-2/3}\,n\,350\sqrt n\big].
\tag{1}
\]
All constants are deliberately loose. The term \(b_d/n\) can be large at individual exceptional bands. For a radial comparison the actual weights are the \(P_d\), and for \(E>0\)
\[
 {\sum_dP_d b_d\over n\sum_dP_d}\le{4P_*S\over nE}
 \le 8E^{1/6}/\sqrt n\le17n^{-1/6}.
\]
It follows from (1) that the \(P_d\)-weighted mean of the consecutive gradient gaps is at least \(z(1-170000000n^{-1/6})>0\). Indeed \(9(g_1^2-1)\le675027n^{-2/3}\); replacing each faster decay power by \(n^{-1/6}\) suffices for the claimed constant. Since \(\sum_d\delta_d F_d=\sum_{d=1}^{n-2}P_d(F_d-F_{d+1})\), this proves strict outward derivative at every nonnatural point of the low-energy ray. At its origin take the limiting gaps with \(a=D\) directly in (1); each is positive. Every intermediate point on a ray to a low-energy target still satisfies the same bound by affinity of \(E\). This establishes strict growth from the original natural point. The proof also shows every individual consecutive gap is positive uniformly in families with \(E=O(n^2)\) and \(\max_d|\delta_d|=o(n)\), for all sufficiently large \(n\); the constants may depend on the energy coefficient.

## The rest of the real permutahedron

For all positive vectors \(x,y\) the earlier bilinear rearrangement reads \(y^T A x\ge(y^*)^TD x^*+(\min x)(\min y)E\), first on vertices and then by linearity on their convex hull, since the reordered vectors are independent of the band profile. A row of each vertex has sum at least \(\lfloor n^2/4\rfloor\), and its mean against any probability vector \(v\) with \(\max v\le h'\) is at least \(1/(4h')-h'/4\). The same two bounds hold for each row of a convex mixture by linearity, with \(v\) fixed during averaging. These are precisely the vertex-specific inputs in the global restriction proof. Its symmetric scaling thus gives \(\operatorname{cap}A/\operatorname{cap}D\ge\exp(3E/(64n^2))\). Its finite Gaussian upper for the doubly stochastic scaling of \(D\) is unchanged, while van der Waerden's lower applies to the positive-off-diagonal scaled \(A\). Thus
\[
 {\operatorname{per}A\over\operatorname{per}D}\ge20^{-20/19}\exp(3E/(64n^2)).
\]
If \(E>68n^2\) this exceeds one. Together with the low-energy comparison this proves the continuous minimization theorem. No implication from vertex minimization to convex-hull minimization is required.

## Uniform stability

In the low-energy argument \(\operatorname{per}B\le4nz\) by expanding any row and using \(c_{ij}\le2z\) and row sum at most \(2n\). On the ray from \(D\) to fixed \(A\) the derivative of \(\operatorname{per}B\) is \(2\sum_d\delta_d F_d/n\) with the fixed endpoint displacements. Their prefix sums are proportional to the local prefix sums at every positive time, and the endpoint energy is \(E=2\sum P_d\). Thus the logarithmic derivative is at least \((1-170000000n^{-1/6})E/(4n^2)>E/(5n^2)\), up to energy \(68n^2\). Scaling factors cancel in the ratio. The large-energy capacity inequality above and \(\log20<3\) give a single bound on the whole permutahedron:
\[
 \log{\operatorname{per}A\over\operatorname{per}D}\ \ge {E\over4096 n^2}.
\]
Indeed \(68(3/64-1/4096)>60/19\). The energy is affine on each ray, and dominates the squared Euclidean displacement.
