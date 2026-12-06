# A sharper bound for the naturally scaled permanent

For every \(n\ge131072\), \(\operatorname{per}(S_0)<1.28\,n!/n^n\). Consequently the established capacity increment proves the full desired logarithmic gain \(L/(256n^2)\) for every permutation with \(L\ge6n^2\).

Use the natural profile from proof.md, with \(x_i=(i+1/2)/n\). Write \(B=J-S_0\) with all \(J_{ij}=1/n\). Its eigenvalues \(\lambda\) are nonnegative, sum to one, and are at most .62 by the natural overlap estimate. Reflection symmetry yields the exact Frobenius identity
\[
 \operatorname{tr} B^2=\sum_{ij} S_{0,ij}^2-1
 =2\left(\sum_i u_i^2\right)\left(\sum_i(i-(n-1)/2)^2u_i^2\right)-1 .
\]
Let \(a=\int g^2,\ b=\int (x-1/2)^2g^2\) for the certified piecewise constant function. These are exact rationals. The integer numerator for \(b\), over \(12M^3G^2\), is \(\sum_i s_i^2[3(2i+1-M)^2+1]\). The total variation of \(g^2\) is at most \(V=2(2.55^2-1.08^2)\). The total variation of the weighted function is at most \(V/4+2.55^2/2\). Thus the two corresponding midpoint averages are below 3.645 and .1801 at every \(n\ge32768\). The certificate gives \(u_i\le e^{.008}g(x_i)/n\), so \(\operatorname{tr}B^2\le 2e^{.032}(3.645)(.1801)-1<.36\).

Use the Gaussian integral and positive majorants proved in ../natural-scaling-and-gaussian-bound.md. On its good region take \(R\ge63n/64,\ \max |Z_i|^2\le1/256,\ c=n/R,\ \epsilon=1/256\). Each reciprocal determinant factor is \((1-y_\lambda)^{-1/2}\), with \(y_\lambda=2\epsilon\lambda+(c^2-\epsilon^2)\lambda^2\). For an upper bound use \(v_\lambda=2\epsilon\lambda+(64/63)^2\lambda^2\), so \(y_\lambda\le v_\lambda<.402\), and \(\sum v_\lambda<.38\). Since \(-\log(1-v)/v\) increases from 1, it is below 1.281 on this interval. The good contribution is below \(\exp(1.281\cdot.38/2)<1.276\). For the bad regions the tilt normalizer is at most \((100/38)^{50/31}<5\) and its tilted coordinate variances at most \(3/n\). Thus the remaining contribution is at most
\[
 5n e^{-n/768}+5 e^{-9n/(2\cdot256^2)}<.002 .
\]
Both summands decrease from the stated threshold. The total is strictly below 1.28. Finally \(\log(1.28)<66/256\); from \(3L/(64n^2)-\log(1.28)\) subtracting \(L/(256n^2)\) leaves a positive surplus if \(L\ge6n^2\). The other displacements require the cofactor bounds.

Replay the integer inequalities with `node frobenius-constants.js profile.json`.
