# Natural path permanent estimates from orders 700 and 1000

For \(S_0\), the symmetric doubly stochastic scaling of \(D_{ij}=|i-j|\),
\[
 \frac{\operatorname{per}S_0}{n!/n^n}<1.29\quad(n\ge700),\qquad
 \frac{\operatorname{per}S_0}{n!/n^n}<1.27\quad(n\ge1000).
\]
This sharpens the dimension range and the second constant of the W853 large-displacement-3000.md estimate. It uses the same 4096-value profile.json and the same complex Gaussian identity. The improvement integrates the determinant bound over the radius with its actual gamma weight.

Put \(B=J-S_0,\ J_{ij}=1/n\). As in the preceding proof \(B\) is positive semidefinite, \(\operatorname{tr}B=1,\ B_{ii}=1/n\). Its profile argument applies at every \(n\ge700\) with the following numerical adjustments, all replayed by the accompanying checker. The extrapolated piecewise-linear profile has row residual less than
\[
 .000001254+2.55(29)/(8n^2)<.000021.
\]
Its raw row overlap is above .386, using the same integral certificate and midpoint error. Inside the log-scale barrier .00013, the normalized overlap stays above .38 and the inverse norm is below 5.77. The actual scale change is at most \(5.77(.000021)/(1-.000021)<.00013\), closing the barrier. The two moment quadrature errors are \(116/(8n^2),65/(8n^2)\) as before. Using the common scale factor \(e^{4(.00013)}\le 1/(1-.00052)\) in the exact Frobenius identity yields \(\operatorname{tr}(B^2)<.315=:\sigma\), hence \(\|B\|_{\rm op}<.562=:\lambda\). The extrapolation, exact row integrals, moment identity and small-quadrature estimates are those of large-displacement-3000.md; its integer profile verification is included in this replay.

Let \(Z\) be the centered circular complex Gaussian of covariance \(B\) and \(g\) an independent standard circular complex Gaussian. The paired Wick identity in natural-scaling-and-gaussian-bound.md bounds the permanent by the expectation of \(\prod_i|g^2/n-Z_i^2|\). With \(R=|g|^2\), after dividing by \(n!/n^n\), the factor \(R^n/n!\) changes its radial probability law to \(\Gamma(n+1,1)\). By circular symmetry absorb the scalar phase into \(Z\). At a fixed \(R\), write \(c=n/R\). For \(\max_i|Z_i|^2\le\epsilon\) use the universal scalar inequality
\[
 |1-w|\le \exp(-\Re w+|w|^2/2)
\]
obtained from \(1+x\le e^x\) with \(x=-2\Re w+|w|^2\). The product is therefore bounded by
\(\exp(-c\Re\sum_i Z_i^2+\epsilon c^2\sum_i|Z_i|^2/2)\). Its unrestricted Gaussian integral is the product of the inverse square roots of
\[
 (1-\epsilon c^2\lambda_i/2)^2-c^2\lambda_i^2
 \ge 1-c^2(\epsilon\lambda_i+\lambda_i^2)
\]
over the eigenvalues \(\lambda_i\) of \(B\). The intervals below have \(c\le4/3\) and \(\epsilon\le.045\); both individual real Gaussian quadratic denominators are positive, also directly from \(c\lambda+\epsilon c^2\lambda/2<1\). Since the costs have maximum at most \(v=c^2(\epsilon\lambda+\sigma)<1\) and sum at most \(c^2(\epsilon+\sigma)\), their determinant majorant is
\[
 D_\epsilon(r)=\exp\!\left[
 \frac{c^2(\epsilon+\sigma)}2 \frac{-\log(1-v)}{v}\right],
 \qquad r=R/n,\quad c=1/r .
\]
It decreases as \(r\) increases.

Put \(r_k=k/200\) for \(150\le k\le200\). Let \(U_k\) be the decreasing rational upper bounds on \(D_\epsilon(r_k)\) computed with the logarithm and exponential series. On the radially good region \(R/n\ge.75\) and the coordinate good region the integral is at most
\[
 U_{200}+\sum_{k=151}^{200}(U_{k-1}-U_k)
                       \exp[-n(1-r_k)^2/2].
\]
Indeed the corresponding step function dominates pointwise, and \(\Pr(\Gamma(n+1,1)\le nr)\le e^{-n(1-r)^2/2}\) for \(0<r\le1\), by the gamma Chernoff bound. Differences are taken between the rounded rational bounds themselves; the checker verifies their monotonicity.

The two exceptional contributions follow from the original AM--GM majorant \(((R+T)/n)^n,\ T=\sum_i|Z_i|^2\), in the original exponential radius integral. Substituting \(R'=R+T\) gives a \(\Gamma(n+1,1)\) density in \(R'\), times \(e^T\). Its Gaussian tilt has normalizer \(\det(I-B)^{-1}\le(1-\lambda)^{-1/\lambda}<4.5\) and each tilted coordinate variance is at most \(1/[(1-\lambda)n]\). Hence a bad coordinate contributes at most \(4.5n e^{-\epsilon(1-\lambda)n}\). With good coordinates and \(R<.75n\), one has \(R'\le(.75+\epsilon)n\), giving at most \(4.5 e^{-n(.25-\epsilon)^2/2}\). All terms decrease throughout the claimed dimension ranges, as checked at their left endpoints.

| Minimum \(n\) | \(\epsilon\) | Good integral upper | Bad coordinate upper | Bad radius upper | Total upper |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 700 | .045 | 1.285797923 | .003208852 | .000001842 | 1.289008617 |
| 1000 | .033 | 1.266671163 | .002376403 | .000000001 | 1.269047566 |

Run `node natural-radial-strata.js profile.json` for the exact rational replay. The standalone natural bound combines with any established lower bound on the permuted capacity and the van der Waerden inequality. The finite smaller orders and the displacement comparison itself are separate.
