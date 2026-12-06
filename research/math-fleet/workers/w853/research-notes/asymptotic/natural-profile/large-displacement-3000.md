# Large-displacement comparison from order 3000

For every integer \(n\ge 3000\) the naturally scaled path matrix \(S_0\) satisfies \(\operatorname{per}S_0<1.29\,n!/n^n\). Every permutation with \(L\ge6n^2\) therefore obeys the logarithmic gap \(L/(256n^2)\). This extends the large-displacement branch separately from the small-displacement proof.

Use the profile array of 4,096 integers. Interpolate linearly between its midpoints as in small-grid.md, now extrapolating the outer affine pieces up to 0 and 1. The value at either endpoint is 1.082089. Each knot has index \(x_i=X_i/T\) and height \(g_i=Y_i/U\) with \(T=8192,\ U=2\cdot10^6\). For a knot interval of integer width \(w=X_{i+1}-X_i\), its contributions to \(\int g\) and \(\int y g(y)\,dy\), with denominators \(2TU\) and \(6T^2 U\), are respectively
\[
 a=w(Y_i+Y_{i+1}),\qquad 3X_i a+w^2(Y_i+2Y_{i+1}).
\]
With cumulative and total integrals of \(g,yg\), calculate \(I(x)=\int |x-y|g(y)\,dy\) at every knot by \(I(x)=2(x\int_0^x g-\int_0^x yg)+\int_0^1 yg-x\int_0^1 g\). The exact integer calculation gives \(\max_{\rm knots}|gI-1|<10^{-6}\), including both endpoints. The slopes have magnitude less than 4 and total variation smaller than 18. On every knot interval \(|(gI)''|<34\), so the error between knots is at most \(34/(8\cdot4096^2)\). For the \(n\)-grid, the quadrature bound from small-grid.md adds \(2.55(29)/(8n^2)\); the row-sum residual is below .0000023.

Compared to the previous step function, the extrapolated \(g\) still differs by less than .00048. Its raw overlap is at least the coarse integral bound from small-grid.md minus the Lipschitz midpoint error. At \(n\ge3000\) it exceeds .391. Continuing the row targets to one inside a log-scale barrier .000016 gives normalized overlap \(>.38\) and inverse norm \(<5.77\). Integrating the log row error closes this barrier, so the new profile is uniformly accurate to this log precision.

The two exact step integrals \(a,b\) in frobenius.md approximate the two integrals of the new profile squared and its central second moment. Their respective absolute errors are bounded by \(\epsilon=2(2.55)(.00048)\) and \(\epsilon/12\). The latter uses \(\int (x-.5)^2=1/12\). For the new piecewise linear \(g\), the derivative variation of \(g^2\) is at most \(2\|g\|_\infty\,\mathrm{TV}(g')+2\|g'\|_\infty\,\mathrm{TV}(g)<116\). For \((x-.5)^2g^2\), use the product rule to bound this variation by \(116/4+2\mathrm{TV}(g^2)+2(2.55)^2<65\). Midpoint quadrature thus adds at most \(116/(8n^2)\) and \(65/(8n^2)\). Substitution into the exact Frobenius identity gives \(\operatorname{tr}B^2<.318\), where \(B=J-S_0\succeq0\). The operator norm is therefore below .564.

In the Gaussian integral take \(R\ge.92n,\ \max |Z_i|^2\le.012\). Write \(c_0=25/23\), and put \(\epsilon_0=c_0^2(.012)/(2(1-c_0(.012)))\). The log-product bound uses this sharper quadratic remainder from the series for \(\log(1-w)\). The good determinant has upper costs \(v_\lambda=2\epsilon_0\lambda+c_0^2\lambda^2<.384\), with sum below .391. The logarithm slope on this range is below 1.265, so the good contribution is below \(\exp(1.265(.391)/2)<1.281\). The tilt normalizer is at most \((1/(1-.564))^{1/.564}<4.5\). The tilted covariance has diagonal at most \(1/((1-.564)n)\). The two exceptional contributions are bounded by
\[
 4.5n\exp[-.012(1-.564)n]+4.5\exp[-(.08-.012)^2 n/2].
\]
Both decrease at and above 3000. Their sum is less than .007 there. The total is below 1.29, and \(\log1.29<6(11/256)\) gives the displacement assertion as in frobenius.md.

Replay the knot identities and rational numerical bounds with `node large-displacement-3000.js profile.json`.
