# A deterministic weighted empirical-age bound on the physical quantile contour

This replaces the uniform empirical discrepancy in the central scalar test by the Anderson–Darling norm. For \(m=n=2k\), write \(e(r)=A_k(r)-(1-r)\), \(j(r)=r(1-r)\), \(\eta^2=\int e^2/j\). The sharp uniform positive exponential-moment radius of \(k\eta^2\) is one, in dense_right_pole_pressure_bridge.md (Git blob 538c4efccad9ebc8100ce1f0191a8bc174f58e89). Thus the full all-sample majorant required by the joint scalar–empirical Gaussian proof can use \(C<1\) and \(m^2<4a(1-C)\) with \(\eta\) in place of \(\|e\|_\infty\). The following three scalar Volterra equations produce such a majorant without a singular endpoint evaluation.

On the scaled true saddle curve let \(b=z\beta\), let \(J\) be the reference age for \(A=1-r\), and assume only that this reference age is nonzero. Put \(X=1-r/2\), \(\lambda=bX/J\), \(g=b(1/J-1)/2\), \(\rho=\Re\lambda\) and \(\sigma=\rho+\min(-A\Re b,(1-A)\Re b)/2\). The age \(\widehat J\) at empirical tail \(A+e\) obeys, with \(R=\widehat J/J-1\),
\[
 R'=-(\lambda+be/2)R+g e .
\]
Its first linear variation is \(S'=-\lambda S+ge\). Both initial values vanish. Define three nonnegative functions, initially zero, by
\[
 L'=-2\rho L+j|g|^2,\quad B'=-2\sigma B+j|g|^2,\quad
 D'=-2\sigma D+\tfrac14 j |b|^2 L .
\]
The variation-of-constants formula and Cauchy–Schwarz with weight \(j\) yield \(|S(r)|\le\sqrt{L(r)}\eta\), \(|R(r)|\le\sqrt{B(r)}\eta\), and, since \((R-S)'=-(\lambda+be/2)(R-S)-beS/2\), \(|R(r)-S(r)|\le\sqrt{D(r)}\eta^2\). These estimates allow either sign of both damping rates.

Apply \(|1+R|\le\exp(\Re R+|R|^2/2)\) before taking the empirical expectation. As in the right physical segment proof, integrating the centered term \(\int S\,d(\mu_k-dr)\) by parts produces \(\int e S'\). Combine its local diagonal \(\Re g\,e^2\) with the original pair diagonal \((\Re b)e^2/2\). The remaining bilinear term costs at most \(\eta^2(\int j|\lambda|^2 L)^{1/2}\). It follows that every sample, including ones with a zero age, has modulus at most
\[
 \exp\left\{kH(z)+k\eta\left(\int j |\psi'_z|^2\right)^{1/2}
       +k C_A(z)\eta^2\right\},
\]
\[
 C_A(z)=\tfrac12\sup_r j(r)[\Re(b/J)]_+
     +\left(\int j |\lambda|^2 L\right)^{1/2}
     +\sup_r \left(\sqrt D+B/2\right).
\]
All integrals and suprema are on the spatial unit interval. The spatial field \(\psi_z\) and action \(H\) are exactly those of the earlier scaled-quantile proof. In a scalar cell the derivative of its weighted norm is controlled by Minkowski in \(L^2(j\,dr)\). Hence the prefix-average scalar estimate from the right segment applies with \(M_j=\sup(\int j|\partial_z\psi'_z|^2)^{1/2}\).

For clarity about the limiting argument, combine the completed-square Gaussian upper bound with a slightly higher uniform exponential moment of \(k\eta^2\). The original DKW inequality still gives tight sup-norm cutoffs for \(\sqrt k e\). Hölder and this tightness allow the joint Taylor expansion on bounded sup-norm events just as before. For the finite-grid determinant argument the same quadratic upper bound holds by approximating continuous piecewise linear real bridges by empirical discrepancies of smooth positive densities. To pass the weighted norm through this approximation, at fixed density choose its deterministic equal-probability midpoint quantiles. Off endpoint cells the uniform CDF error is \(O(1/k)\), and \(\int_{c/k}^{1-c/k}1/j=O(\log k)\). On the two endpoint cells the continuous density is bounded and a fixed number of sample quantiles lies there; each first/last quantile is a fixed positive distance in units \(1/k\) from its respective endpoint. Direct integration gives weighted squared error \(O(k^{-2})\) on those cells. Thus the empirical approximations converge in the weighted norm. Finally Brownian bridge grid interpolants are conditional means in the weighted Hilbert space, so Jensen bounds their weighted exponential moments by those of the full Brownian bridge. This establishes the same nonzero leading prefactor and the same normalized winding inference where the weighted inequalities and the outer tails are verified.
