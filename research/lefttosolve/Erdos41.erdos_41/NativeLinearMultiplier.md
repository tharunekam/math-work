# Linear old-site modes multiplied by an arbitrary native polynomial

Suppose \(A\subset\mathbb Z\) is an ordinary \(B_{2s+1}\) set, where \(s\ge1\). For a linear form \(f=\sum_{a\in A}c_a e(a\theta)\) and any trigonometric polynomial \(P\) with Fourier support in \(sA-sA\), one has
\[
 c_s\|c\|_2^2\|P\|_2^2\le\int_{\mathbb T}|fP|^2
 \le C_s\|c\|_2^2\|P\|_2^2 . \tag{1}
\]
Both inequalities hold for arbitrary complex inputs, including signed native test polynomials. In particular the normalized density \(|P|^2/\|P\|_2^2\) sees a two-sided Riesz sequence on the old sites even though its Fourier support can lie in \(2sA-2sA\). These statements have a different spectral hypothesis from the measure theorem [NativeRieszBounds.md](NativeRieszBounds.md).

**Exact identity before estimating.** Associate to every native frequency \(d=\sum u_i-\sum v_i\) its vector of signed site multiplicities \(\alpha_d\). The \(B_{2s}\) property ensures that this vector is independent of the chosen representation. Under iid Haar circle variables \((Z_a)\), set \(F=\sum c_a Z_a\), \(Q=\sum \widehat P(d)Z^{\alpha_d}\). Then
\[
 \int_{\mathbb T}|fP|^2=\mathbb E|FQ|^2,\qquad
 \mathbb E|Q|^2=\|P\|_2^2. \tag{2}
\]
Two monomials in \(fP\) with physical frequencies \(a+d,b+e\) coincide exactly when their formal vectors \(\mathbf1_a+\alpha_d,\mathbf1_b+\alpha_e\) coincide. In the nontrivial direction, cross-adding the native representations uses \(2s+1\) sites on each side. Parseval now groups exactly the same complex coefficients on both sides of (2).

The reverse also gives an exact test at this order. If a \(B_{2s}\) row has a nontrivial \((2s+1)\)-sum equality, separate one site \(a,b\) on either side, split each remaining \(2s\)-tuple into two \(s\)-lists, and move one list across from each side. This gives \(a+d=b+e\) but different formal vectors. Necessarily \(a\ne b\) and \(d\ne e\) by \(B_{2s}\) and torsion-freeness. Take \(f=e(a\theta)+e(b\theta)\), \(P=e(d\theta)+e(e\theta)\). The physical equality merges two distinct formal outputs with positive coefficients; no term can remove the increase. Thus (2) for all such two-term inputs is equivalent to \(B_{2s+1}\) among \(B_{2s}\) rows.

**A uniform reverse product estimate in the independent model.** Normalize the two norms on the right of (1) to one. A bounded-degree polynomial such as \(Q\), of total absolute degree at most \(2s\), satisfies \(\|Q\|_4\le K_s\) by the color decoupling and scalar fourth-moment estimate proved in [HigherPositiveSpectrum.md](HigherPositiveSpectrum.md). Also \(\mathbb E|F|^4\le2\), so Cauchy–Schwarz gives the upper bound in (1).

For every \(\eta>0\) there is \(\varepsilon>0\) such that \(\mathbb P(|F|\le\varepsilon)\le\eta\), uniformly in finite normalized coefficient vectors. Here is a compactness proof. If this failed, a sequence with radii decreasing to zero would have small-ball probabilities bounded below by some \(\eta>0\). If its largest coefficient stays bounded below along a subsequence, condition on all other coordinates. The allowed arc of that fixed-radius circle cut out by a disk of radius shrinking to zero has normalized length tending uniformly to zero. Otherwise the largest coefficient tends to zero. The two-dimensional triangular array of independent real and imaginary parts satisfies the Lindeberg central limit theorem (the summands are bounded by that largest coefficient, have mean zero, and their total covariance is \(I_2/2\)). Its limit is the nonatomic standard circular Gaussian, which again rules out the stated small-ball probabilities, by first enclosing all shrinking disks in one fixed disk and then decreasing its radius.

Take \(\eta\) with \(K_s^2\sqrt\eta\le1/2\). Cauchy–Schwarz gives \(\mathbb E[|Q|^2\,1_{\{|F|\le\varepsilon\}}]\le1/2\), while \(\mathbb E|Q|^2=1\). The remaining event contributes at least \(\varepsilon^2/2\) to \(\mathbb E|FQ|^2\). This proves the lower estimate.

**The order requirement is sharp for the universal pair of bounds.** There is an infinite ordinary \(B_{2s}\) row with \(sA-sA=\mathbb Z\) by the finite-prefix construction in [NativeHigherTuran.md](NativeHigherTuran.md). On this row \(P\) may be any trigonometric polynomial. Normalized squares of Dirichlet kernels can concentrate around the zero of \(e(a\theta)-e(b\theta)\) at \(\theta=0\), making the lower quotient tend to zero. The same kernels concentrate around the common maximum at zero of the normalized positive linear form on any \(n\) sites, making the upper quotient approach \(n\). Thus neither direction has its asserted uniform constant across \(B_{2s}\) rows.

The checker computes exact squared norms on an integer frequency histogram and an independent vector histogram for complex linear and native coefficients. The all-order norm estimates are paper proofs.
