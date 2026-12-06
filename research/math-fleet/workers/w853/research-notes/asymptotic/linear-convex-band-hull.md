# The ordinary linear convex hull of the band profiles

For \(n\ge3\), let \(D_{ij}=|i-j|\), \(0\le i,j<n\). Take a real profile \(a_0=0,\ (a_1,\ldots,a_{n-1})\) in the convex hull of the permutations of \(1,\ldots,n-1\); put \(A_{ij}=a_{|i-j|}\). Define
\[
                 E=\sum_{i,j}(A_{ij}-D_{ij})
                   =2\sum_{d=1}^{n-1}(n-d)(a_d-d).
\]
There is an absolute \(N\) such that for every \(n\ge N\) and every such profile,
\[
             \log\frac{\operatorname{per}A}{\operatorname{per}D}
                         \ \ge\ \frac{E}{64n^2}.
\]
The inequality is uniform arbitrarily close to the natural vertex. Every other profile has \(E>0\). Here the convex combination is taken in the original band weights. Convex combinations of their logarithms are a different domain.

## Uniformity for real profiles

Write \(A=\sum_\pi\theta_\pi A_\pi\), \(\delta_d=a_d-d,\ L=\sum_d\delta_d^2\), and \(L_\pi=\sum_d(\pi(d)-d)^2\). The sum of the entries in \(A_\pi-D\) is \(L_\pi\), by invariance of both the sum and the sum of squares of the permuted labels. Thus \(E=\sum\theta_\pi L_\pi\), independently of the representation. Each nonidentity has \(L_\pi\ge2\). Convexity and the triangle inequality give the two distinct estimates
\[
            L\le E,\qquad \sqrt L\le \sum\theta_\pi\sqrt{L_\pi}\le E/\sqrt2.
\]
The second is needed for arbitrarily small positive \(E\).

For every positive vector \(x\), the function \(\sum_i\log(Bx)_i-\sum_i\log x_i\) is concave in the entries of \(B\) on these matrices. Taking the infimum over \(x\) shows that \(\log\operatorname{cap}(A)\ge\sum\theta_\pi\log\operatorname{cap}(A_\pi)\). The previous quantitative capacity estimate for vertices gives \(\log(\operatorname{cap}(A)/\operatorname{cap}(D))\ge3E/(64n^2)\). The lower normalized-permanent bound of van der Waerden on the scaling of \(A\) and the natural upper bound of the finite Gaussian comparison independently imply
\[
 \log(\operatorname{per}A/\operatorname{per}D)
       \ge 3E/(64n^2)-(20/19)\log 20 .
\]
This proves the result when \(E\ge256n^2\).

Every \(B=D+t(A-D),\ 0\le t\le1\), remains a mixture of vertices. In each row of a vertex at most \(n/8+1\) entries lie below \(n/16\). For a fixed column position where the mixture weight is below \(n/32\), a vertex drawn from the mixture has weight below \(n/16\) with probability greater than \(1/2\), by Markov's inequality. Summing these probabilities shows that at most \(n/4+2\) entries of each row of \(B\) are below \(n/32\). By symmetry the analogous column bound holds. In particular any two rows share at least \(n/4\) columns with both entries at least \(n/32\), for all large \(n\). The zero diagonal and positive off-diagonal support still gives a unique symmetric positive Sinkhorn scaling.

Here are the resulting changes to the prior determinant-stability proof. Its argument with the large-entry row set works with \(n/32\) in place of \(n/16\): the squared mass bound, upper and lower \(O(1/n)\) scaling factors, common overlap, uniform spectral gap, and uniform bound on \((I+S_t)^{-1}\) all hold with absolute constants. The differentiation estimates of that note depend only on the profile perturbation \(\delta\) and its Euclidean norm. Thus the displacement \(H=S_1-S_0\) of the doubly stochastic scalings satisfies
\[
 \|H\|_F=O(\sqrt L/n^{3/2}),\quad
 \|H\|_{\max}=O(\sqrt L/n^2),\quad
 \|H\|_*=O(\sqrt L/n).
\]
The second derivative of the normalized log-determinant \(\Psi_t=-\frac12\log\det(I-(S_t-\mathbf1\mathbf1^{\mathsf T}/n)^2)\) is \(O(L/n^3)\). Its first derivative at the natural endpoint has the form \(\sum_d\delta_d q_d\), where \(q\) depends only on \(D\) and its neighboring differences are \(O(n^{-3})\). The vertex Taylor argument bounds this linear form by \(O(L_\pi/n^3)\) in absolute value on each displacement \(\pi(d)-d\). Taking the mixture bounds \(|\Psi'_0|\) by \(O(E/n^3)\). Hence the endpoint determinant correction is \(O(E/n^3)\).

For \(E\le256n^2\), bounded nuclear norms at both endpoints follow from \(L\le E\). The first-order normalized-permanent expansion gives a log-permanent gain at least \(3E/(64n^2)-O(E/n^3+1/n)\). For sufficiently large absolute \(M,n\) this establishes the stated bound on \(Mn\le E\le256n^2\). At \(0<E<Mn\), the previous analytic-tube argument applies at radius \(n/\sqrt L\), using the displacement estimates above. The explicit finite-size correction changes by \(O(\sqrt L/n^{5/2})\), and its holomorphic remainder changes by \(O(\sqrt L/n^3)\). Combining the three errors and using \(\sqrt L\le E/\sqrt2\) gives \(o(E/n^2)\) uniformly, including infinitesimal perturbations of the vertex. If \(E=0\), all positive mixture weights are attached to the identity. This finishes the proof.

The inputs are the W853 quantitative capacity/finite comparison (24841e113e05d75ab76de6ba4c3bafdca050aaf8), scaled determinant stability (fedac4a04cc7c862ced3487a397c047add399e37), analytic expansion (9b8bd28d1803d6a85e042fb32cd0edc68d2f35dd) and small-displacement variation (e1acb191e08aa81ee5151926ef54dc35315d9461). The starting order in this theorem remains unquantified.

## Derivatives at the natural vertex

For the natural cofactors \(C_{ij}=\operatorname{per} D_{\widehat i,\widehat j}\), put \(F_d=\sum_{i<n-d}C_{i,i+d}\). For any \(d<e\), differentiate the preceding result from the right along the segment from \(D\) to the transposition \(d,e\). The log-permanent derivative is \(2(e-d)(F_d-F_e)/\operatorname{per}D\) and the derivative of \(E\) is \(2(e-d)^2\). Thus at every sufficiently large order
\[
            F_d-F_e\ \ge\ \frac{(e-d)\operatorname{per}D}{64n^2}.
\]
This concerns the unweighted band sums; the expected number of matched edges in band \(d\) has the different numerator \(2dF_d\).

There is also an effective comparison for finite orders from insertion alone. For \(n\ge64,\ g=e-d,\ \Delta=A_{(d,e)}-D,\ P(t)=\operatorname{per}(D+t\Delta)\), put \(\eta=150000g(g+1)/n^2\). Then
\[
 \left|\frac{P(1)-P(0)-2g(F_d-F_e)}{P(0)}\right|
          \le \frac{1024g}{n}(e^\eta-1).
\]
All entries on this segment are at most \(n\). Each row and column has at most \(n/4+5\) entries below \(n/8\), since only four entries vary. The usual two-edge insertion with at least \(n/4\) good row choices bounds each one-step child permanent by \(256/n^2\) times its parent through deletion depth three.

Take as parent a single-deletion cofactor \(Q(t)\), and compute \(Q'\) by the two orientations of the bands \(d,e\). For one orientation compare the omitted columns \(j=i+d,\ j'=i+e\) at common available starting rows. Where both columns are allowed, their common-child expansions differ by at most \((n+8)g(256/n^2)^2 Q\), since the natural column difference has absolute sum at most \(ng\) and their changed entries add at most \(8g\). At most two common starts lose a deleted column, and at most \(g\) end starts have no partner. Each unmatched cofactor is at most \((256/n^2)Q\). The reverse orientation is treated with the same argument. Consequently
\[
 |Q'|/Q \le 2g\{n(n+8)g(256/n^2)^2+(g+2)256/n^2\}\le\eta .
\]
This yields \(|Q(t)-Q(0)|\le Q(0)(e^\eta-1)\). Summing it in \(P'(t)-P'(0)\) over at most \(4n\) changed entries and integrating proves the finite comparison.
