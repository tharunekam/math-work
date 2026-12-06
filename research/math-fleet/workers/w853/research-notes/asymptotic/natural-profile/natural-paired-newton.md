# Natural fourth trace and paired Newton bounds

For the symmetric doubly stochastic scaling \(S_0\) of the order-\(n\) path distance matrix, put \(B_0=J-S_0,\ J_{ij}=1/n\), and \(H_n=\mathrm{per}(S_0)/(n!/n^n)\). The following are upper bounds, uniform over every order above the indicated threshold.

| Minimum order | \(\operatorname{tr}B_0^2\) | \(\operatorname{tr}B_0^4\) | \(\|B_0\|_{\rm op}\) | \(H_n\) |
|---:|---:|---:|---:|---:|
| 700 | .311880 | .067194 | .510 | 1.195157 |
| 1000 | .311474 | .066382 | .508 | 1.193853 |
| 1500 | .311258 | .065948 | .507 | 1.193008 |
| 3000 | .311128 | .065688 | .507 | 1.192323 |

## Four-variable midpoint quadrature

Use the extrapolated linear profile \(g\) at the 4096 midpoints from natural-radial-strata.md (38cc2adac85c7304dfa4d9d1c638bebb39cd296e). That certificate gives \(g\le2.55,\ |g'|\le4\), and \(\mathrm{TV}((g(x)|x-y|)')\le29\), uniformly in \(y\). Its row residual at order \(n\) is at most \(r=.000001254+2.55(29)/(8n^2)\). The proof there, for every \(n\ge700\), gives pointwise \(e^{-\epsilon}g(x_i)\le a_i\le e^\epsilon g(x_i)\) for the true scales \(a_i=nu_i\), where \(x_i=(i+1/2)/n,\ \epsilon=5.77r/(1-r)\). In particular the row masses of the raw profile distance matrix are at most \(1+r\).

Write \(K(x,y)=1-g(x)g(y)|x-y|\). Its absolute value is at most one. Indeed the checker bounds the natural distance kernel by 1.752 on all of \([0,1]^2\), using upper bounds on \(g\) in 128 equal cells from the 4096 knots and their step approximation error .00048. This also gives \(|1-a_i a_j|x_i-x_j||\le1\), by \(1.752 e^{2\epsilon}<2\). The one-coordinate Lipschitz constant of \(K\) is less than 16.71 and the total variation of its derivative is at most \(2.55(29)<74\). For \(p=2,4\), consider \(F(x_1,\ldots,x_p)=\prod_{j=1}^p K(x_j,x_{j+1})\) with cyclic subscripts. In any one coordinate, two factors vary with that coordinate, including the identical-factor case \(p=2\). The total variation of the partial derivative is at most \(2(74)+2(16.71)^2<707\), by the product rule and \(\lVert K\rVert_\infty\le1\). Uniform composite midpoint error for a function whose derivative has variation \(V\) is at most \(V/(8N^2)\) on \(N\) equal intervals. Replacing the \(p\) coordinate measures successively bounds the difference between the \(n\)- and \(M\)-grid averages by \(707p(n^{-2}+M^{-2})/8\). Replacing the \(p\) raw factors by their true factors in the \(n\)-grid product costs at most \(p(e^{2\epsilon}-1)(1+r)\): telescope the product with all its other factors bounded by one, and average the raw distance kernel in the changed factor. The true product average equals \(\operatorname{tr}B_0^p\).

At \(M=1024\) each midpoint value of \(g\) is the average of two consecutive fine knots. The certificate calculates both powers of the resulting rational matrix exactly. For its fourth trace it sums the squares of entries of its square. Each sum \(\sum_j g_j^2|i-j||k-j|\) for \(i\le k\) is the unrestricted quadratic moment with weight \((j-i)(j-k)\) minus twice its contribution from \(i\le j<k\). Prefix sums of \(j^d g_j^2\), \(d=0,1,2\), therefore suffice, with total work \(O(M^2)\). The coarse second and fourth traces are at most .310886200 and .065205960. The operator bound follows from the fourth trace.

## Paired terms at low degree

Keep the PSD complex Gaussian \(Z\), elementary symmetric polynomials \(e_k\), and absolute Newton estimates \(c_k\) from natural-newton-bound.md (182dd3f4ff02fd67fc0f0b55fc38a9b8699bb1db). Let \(p_j=\sum_i Z_i^j\). In the formal exponential \(\sum_k e_k t^k=\exp(\sum_{j\ge2}(-1)^{j-1}p_j t^j/j)\), the term using only \(p_2\) is \(Q_{2h}=(-p_2/2)^h/h!\), \(Q_{2h+1}=0\). The normalized tensor norms of the purely paired terms are bounded by \(b_0=1,\ b_{2h}=\sqrt\sigma\,b_{2h-2}/(2h),\ b_{2h+1}=0\), where \(\sigma\ge\operatorname{tr}B_0^2\). The sum of absolute normalized norm bounds for all remaining terms is at most \(c_k-b_k\), term by term in the same Newton generating function, including when \(\sqrt\sigma\) is rounded upward in both recurrences. Thus
\[
 \mathbb E|e_k|^2\le \mathbb E|Q_k|^2+k!(c_k^2-b_k^2).
\]
This retains the actual Gaussian norm of all terms with only pair factors.

The values \(L_h=\mathbb E|Q_{2h}|^2\) have generating function \(\sum_{h\ge0}L_h s^{2h}=\det(I-s^2B_0^2)^{-1/2}\). Indeed diagonalize the real symmetric covariance by a real orthogonal matrix, express \(p_2=\sum_i\lambda_i G_i^2\) with independent standard circular normals, and integrate \(\exp(s\,\Re p_2)\). The scalar factor is \((1-s^2\lambda_i^2)^{-1/2}\) near zero. Global phase invariance leaves only terms with equal powers of \(p_2\) and its conjugate. Logarithmic differentiation gives \(L_0=1,\ 2h L_h=\sum_{j=1}^h\operatorname{tr}(B_0^{2j})L_{h-j}\). Use the verified second trace for \(j=1\) and the fourth trace times \(\|B_0\|_{\rm op}^{2j-4}\) thereafter.

Use the signed Wick expansion for \(H_n\) from natural-newton-bound.md, discarding odd terms. For even \(k\le34\) multiply the last coefficient estimate by \(n^k/(n)_k\). Each upper bound is nonincreasing above its order threshold. For even \(k\ge36\) retain the previous uniform tail from the same source with \(\sigma=.315,\lambda=.562\), less than \(5.2\cdot10^{-8}\). The checker uses rational arithmetic and rational square-root ceilings throughout. Run node natural-paired-newton.js profile.json with the existing natural-profile/profile.json data.
