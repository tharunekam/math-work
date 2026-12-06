# Every adjacent exchange in the original path at orders at least 1000

Let \(D_{ij}=|i-j|\) for \(0\le i,j<n\). Interpolate from \(D\) to its exchange of the two distances \(d,d+1\), where \(1\le d\le n-2\). The permanent has strictly positive derivative at every interpolation time \(0\le t\le1\) when \(n\ge1000\). This includes all middle distances. The remaining orders \(n<1000\) for general \(d\), and compositions of exchanges based at other label permutations, are separate.

The numerical input is the W853 natural scaling enclosure valid for every \(n\ge1000\). Write \(a_i=n u_i\) for the natural symmetric Sinkhorn scale, so \(B^0_{ij}=a_i a_j|i-j|/n\) has every row and column sum \(n\). With \(l=43/40,\ m=64/25,\ v=207/50,\ b_0=89/50,\ \kappa=19/50\), the input consists precisely of
\[
 l\le a_i\le m,\quad n|a_{i+1}-a_i|\le v,\quad \max B^0_{ij}\le b_0,\quad
 \sum_k\min(B^0_{ik},B^0_{jk})\ge n\kappa.
\]
The scale is symmetric and increases toward its midpoint since \(1/a_i=\sum_j |i-j|a_j/n^2\) is convex and symmetric. Its mean is at most \(T=2n/((n-1)l)\), by that formula at an endpoint. Its mean square is at most \(V=(m+l)T-ml\), by \((m-a_i)(a_i-l)\ge0\).

## Scaling the interpolated matrix at its natural weights

Let \(A=(D+t(E_d-E_{d+1}))/n\), where \(E_k\) is the indicator of both orientations of band \(k\). Keep \(a\) fixed and put \(B_{ij}=a_i A_{ij}a_j\). A row or column of \(B\) has sum \(n+h_j\). Extending \(a\) by zeros, its defect is
\[
 h_j=(t a_j/n)(a_{j-d}-a_{j-d-1}+a_{j+d}-a_{j+d+1}).
\]
In particular \(|h_j|\le h:=2m^2/n\). The total variation of the extended sequence \(a\) is exactly \(2\max a\le2m\), so \(\sum_{0\le j<n}|h_j|\le4m^2/n\) and \(\sum_{j=0}^{n-2}|h_{j+1}-h_j|\le8m^2/n\). Also \(B_{ij}\le b:=b_0+m^2/n\), and each column has absolute perturbation sum at most \(4m^2/n\).

For adjacent columns, \(\sum_k|B_{k,j+1}-B_{kj}|\le W:=2mT+8m^2/n\). Indeed the natural difference splits into the distance increment with scale \(a_{j+1}a_k\), of absolute sum at most \(mT\), and the scaling difference with the old distances, of constant sign. The two terms sum to zero after summing over \(k\), by the natural column equations, so the absolute sum of the second term is also at most \(mT\). At the special row \(i=j-d\), the adjacent entries of \(A\) are \((d+t)/n,(d+1-t)/n\), giving
\[
 n|B_{i,j+1}-B_{ij}|\le H:=m^2+mv .
\]

## Uniform one-hole exchanges of scaled minors

Let \(g_r\) bound the ratio of two permanents of \(B\) that delete \(r\) rows and \(r\) columns and exchange a single deleted index. All relevant permanents are positive: each retained row and column has at most one zero and the retained order is at least two. At \(N=1000\) one may start with \(g_{65}=100\). Here is a direct bound. For the unscaled normalized \(A\), insert a row and column into a one-step subminor of a size \(s=n-65\) permanent. In a matching \(\sigma\), replacing \(k\to\sigma(k)\) by \(i\to\sigma(k),k\to j\) multiplies its weight by at least \(A_{i,\sigma(k)} A_{kj}\), since all original entries are at most 1. The output matching identifies the chosen \(k\). In either list the \(h\)-th smallest value is at least \(\max(0,h-2)/(2n)\): there is at most one zero and at most two of each distance before swapping, and in the affected double pair the larger value is at least \(d+1/2\). Deleting entries increases the order statistics. Reverse rearrangement in the \(s-1\) choices thus gives a total multiplier at least \(I=(s-4)((s-4)^2-1)/(24n^2)\). Every such one-step permanent is at most \(1/I\) times its parent. Expanding an exchanged row, its positive difference from the old one is therefore at most \(n/I\) times the old permanent. Scaling raises the deletion ratio by at most \(m/l\). The resulting \((m/l)(1+n/I)<100\) is checked at 1000 and decreases thereafter.

For \(1\le r<65\) set
\[
 U_r=(n+h)/(n-h-rb),\qquad
 K_r=(n\kappa-8m^2/n-rb)/(n+h).
\]
Expand two exchanged-row permanents along the exchanged rows over the same \(n-r\) columns. Their raw sums have ratio at most \(U_r\). The normalized row probability distributions supported on these columns have overlap at least \(K_r\): the full natural overlap loses at most the sums of both perturbations and at most \(rb\) upon deleting columns. The common deeper cofactor weights range between 1 and \(g_{r+1}\) after normalization. For probability vectors \(p,q\) of overlap at least \(K_r\), the ratio of their expectations of these weights is at most \(1+(1-K_r)(g_{r+1}-1)\), by subtracting the two expectations and using that the denominator is at least 1. The same applies to columns by symmetry. Therefore one can use the recursion
\[
              g_r=U_r[1+(1-K_r)(g_{r+1}-1)].
\]
At \(N\), \(g_1\le1.013279489,\ g_2\le1.018401195\), using upward rounding at every step. Larger orders improve \(U_r\) and \(K_r\), so these bounds hold throughout.

## Adjacent local changes and the positive main term

Write \(c_{ij}\) for the permanent of \(B\) deleting row \(i\), column \(j\), and \(z=\min c_{ij}\). Every \(c_{ij}/z\) is in \([1,g_1^2]\). In the difference \(c_{ij}-c_{i,j+1}\), expand along the columns \(j+1,j\). The common two-deletion weights, indexed by \(k\ne i\), range in \([1,g_2]\) after normalization. Center these weights at \((g_2+1)/2\). The unweighted difference of the two truncated column sums has absolute value at most \(|h_{j+1}-h_j|+|B_{i,j+1}-B_{ij}|\), while the absolute sum of all entry differences is bounded by \(W\). The same normalization gives the lower bound \(n-h-b\) for \(c_{ij}\) in these weighted-sum units. Thus, whenever \(i=j-d\),
\[
 \frac{|c_{ij}-c_{i,j+1}|}{c_{ij}}
 \le
 \frac{(g_2+1)(|h_{j+1}-h_j|+H/n)+(g_2-1)W}{2(n-h-b)} .
\]

Apart from the same positive scale factor, the upper band cofactor sum is \(F_d=\sum_{i<n-d}a_i a_{i+d}c_{i,i+d}\). To lower-bound \(F_d-F_{d+1}\), first give both terms in each adjacent difference the same cofactor \(c_{ij}\), \(j=i+d\), and retain the last unmatched positive term. If every cofactor is replaced by \(z\), the resulting difference divided by \(z\) is at least \(a_0^2\ge l^2\). Indeed each level set of \(a\) is a central interval; for any two central intervals their overlap, after shifting one by \(d\), is nonincreasing for integer \(d\ge0\). Decomposing into the nonnegative linear combination of these intervals proves the claim, since the whole-interval pair alone decreases by \(a_0^2\) per shift. Restoring \(c_{ij}\) costs at most \(z(g_1^2-1)m(m-l)\): only increases of \(a_j\) contribute to this possible loss and the sum of all positive increments is at most \(m-l\).

Finally, by Cauchy–Schwarz \(\sum_{i<n-d-1}a_i a_{i+d+1}\le nV\), while \(a_i a_{i+d+1}\le m^2\). Apply the last local cofactor inequality and the total variation of \(h_j\) to the error from the distinct cofactors. The complete loss in units of \(z\) is at most
\[
 (g_1^2-1)m(m-l)+
 \frac{g_1^2}{1-(h+b)/n}
 \left[\frac{g_2+1}{2n}\bigl(HV+8m^4/n\bigr)+\frac{g_2-1}{2}VW\right].
\]
Each upper term decreases with \(n\). The exact rational checker gives a loss below \(0.538049295\) at 1000, compared to \(l^2=1849/1600=1.155625\). Thus \(F_d-F_{d+1}>0.617z\). By symmetry and the permanent derivative formula this proves the strict derivative and the strict increase under the complete adjacent exchange.
