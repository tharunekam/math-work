# Certified natural scales and row overlap

For each \(n\ge32768\), let \(S=UDU\) be the doubly stochastic scaling of \(D_{ij}=|i-j|\). The following simultaneous bounds hold:
\[
  1.06<n U_{ii}<2.57,\qquad \min_{a,b}\sum_j\min(S_{aj},S_{bj})>.38 .
\]
The certificate comprises one fixed symmetric array of 4,096 integers and an integer verifier. The bounds are uniform over all integer dimensions in the interval, including dimensions that do not divide the array length.

Use \(M=4096,\ G=10^6\), and the piecewise constant function \(g\) with value \(s_j/G\) on the \(j\)-th equal interval of \([0,1]\). Take right-closed convention only at the rightmost endpoint. The array is symmetric, increases to the center, and takes values between 1.082353 and 2.541935. Its total variation is at most \(2(2.55-1.08)\).

Write \(I(x)=\int_0^1|x-y|g(y)\,dy\), \(x_j=(j+1/2)/M\). Outside the cell containing \(x_j\), midpoint integration is exact; on that cell the contribution is \(s_j/(4GM^2)\). Hence
\[
 g(x_j) I(x_j)=
 \frac{s_j(4\sum_k s_k |j-k|+s_j)}{4G^2 M^2}.
\]
The verifier computes every numerator and bounds the absolute residual from one by \(10^{-5}\). For every point of the cell the change costs at most \(2.55^2/(2M)\), since \(I\) is \(2.55\)-Lipschitz. For \(x\) fixed, the total variation in \(y\) of \(|x-y|g(y)\) is at most \(2.55+2(2.55-1.08)\), by the product variation inequality. Riemann midpoint error on the \(n\)-grid is bounded by this variation divided by \(n\), even at jump points, by summing the local oscillations. Put \(x_i'=(i+1/2)/n\), \(h_i=g(x'_i)/n\). The row sums \(r_i=h_i\sum_j |i-j|h_j\) satisfy
\[
 |r_i-1|\ \le 10^{-5}+2.55^2/(2M)+2.55(2.55+2(2.55-1.08))/32768<.00124 .
\]
In particular \(|\log r_i|<.00125\).

For overlap, divide the unit interval into \(C=128\) equal cells, and let \(v_a\) be the smallest value of \(g\) in cell \(a\). For any row point in cell \(a\) and column point in \(c\), their distance is at least \((|a-c|-1)_+/C\). There are at least \(n/C-1\) grid midpoints in each cell. For the rows of \(H D H\), \(H=\operatorname{diag}(h_i)\), this gives the overlap lower bound
\[
 (1-C/n) C^{-2}
 \sum_c v_c \min(v_a(|a-c|-1)_+,v_b(|b-c|-1)_+).
\]
The verifier minimizes this expression over all pairs \(a,b\), with \(n=32768\) in its increasing prefactor. The resulting rational exceeds \(0.39204\).

For completeness the residual controls the true scaling without relying on numerical convergence. Continue the positive scales \(u(t)\) from \(h\) to row targets \(b_i(t)=r_i^{1-t}\). Their defining equations are \(u_i\sum D_{ij}u_j=b_i\). The Jacobian in log coordinates is \(I+P\), where \(P_{ij}=u_iD_{ij}u_j/b_i\) is a stochastic matrix. Within the barrier \(\max|\log(u_i/h_i)|\le.008\), its row overlap is at least \(.39\,e^{-.016}/1.00124>.38\), since every matrix entry has the same lower multiplicative bound. If a stochastic matrix has overlap \(\beta>0\), it contracts oscillation by \(1-\beta\); its invariant probability exists, and on functions of invariant mean zero the inverse series for \(I+P\) converges. The constant component has inverse factor \(1/2\). Thus \(\|(I+P)^{-1}\|_\infty\le1/2+2/\beta<5.77\). The implicit function theorem applies, and the derivative in log scales has norm at most \(5.77\,\max|\log r_i|<.00722\). Integration preserves the strict barrier all the way to \(t=1\) (compactness and the same Jacobian extend the solution at any putative first endpoint). The resulting matrix is doubly stochastic and has overlap \(>.38\). The established barriers give \(1.082353 e^{-.008}>1.06\) and \(2.541935e^{.008}<2.57\), as asserted.

Array generation used iteration only to choose rational entries. The proof uses their integer values, with no convergence assumption. Replay in this directory with `node verify.js profile.json`.
