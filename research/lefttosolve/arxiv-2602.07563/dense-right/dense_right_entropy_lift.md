# A joint empirical saddle test with the Cameron–Martin entropy norm

Use the ordered uniform-label formula and the complex analytic local action \(\Phi_v(z,e)\) of the joint Gaussian lemma (19528c8c98cf3ddfb679b12771544b81e6028707). The true saddle is \((z,e)=(1,0)\), with \(D\Phi=0\). The real scalar dilation is \(z\), the empirical survival perturbation is \(e\), and \(H_*=\Re\Phi(1,0)\). Let \(Q_v\) denote the half Hessian there. The following conditional lifting theorem replaces the uniform Kolmogorov quadratic bound \(C<2\) by an entropy variational condition and a Hilbert norm test. It does not presume that these new conditions hold on the entire right arc.

On the compact parameter set assume the saddle and quantitative ray rotation/integrable extreme tails of the physical problem. For a real probability measure \(\mu\) on \([0,1]\), write \(A_\mu=\mu([r,1])\), \(X_\mu=(1+A_\mu)/2\), and let \(J_\mu'=b[X_\mu-(X_\mu-v)J_\mu]\), \(J_\mu(0)=1\), \(b=z\beta\). On every remaining compact real scalar interval in \((0,\infty)\) define the real action
\[
 B_v(z,\mu)=-\Re(zT_*)+\int\log|bJ_\mu|\,d\mu
             -\frac12\int(\Re b) A_\mu(1-A_\mu)\,dr.
\]
The logarithm allows the value minus infinity. The exact physical integrand in modulus is \(\exp(k B_v(z,\mu_k))\) under independent uniform labels with empirical law \(\mu_k\).
Assume both inequalities
\[
 B_v(z,\mu)-D(\mu\|dr)<H_*,\qquad(z,\mu)\ne(1,dr),                         \tag{1}
\]
\[
 \Re Q_v(w,h)\le -c w^2+(1/2-c)\int_0^1|h'|^2dr                          \tag{2}
\]
with one \(c>0\), every real \(w\) and every real absolutely continuous bridge \(h\) with square-integrable derivative. Then the joint scalar and Brownian bridge saddle limit holds uniformly, with a nonzero Gaussian prefactor bounded away from zero. Along a closed physical contour with the same coherent external factors as in the original joint lemma this also gives zero winding.

## Fixed-scale deviations

The real action is upper semicontinuous jointly in \(v,z,\mu\), with weak measure topology. Weak convergence implies pointwise convergence of the empirical survival at atom-free spatial points and hence convergence in spatial \(L^1\). Variation of constants then gives uniform convergence of the reference ages. Truncating the logarithm from below at a finite negative constant gives a continuous integral. Decreasing this cutoff to minus infinity proves upper semicontinuity. The other terms are continuous by the same \(L^1\) convergence. The Kolmogorov distance of \(\mu\) to the *fixed continuous uniform law* is continuous in the weak topology even at atomic \(\mu\): the usual shifted CDF comparison for nearby probability laws changes this distance by at most twice the horizontal/vertical shift. Consequently compactness and (1) give strict uniform separation outside every fixed neighborhood of the saddle. The elementary upper Sanov bound and the bounded-above Laplace upper bound give an exponentially small integral there. For a direct proof of this upper bound, use the variational definition of relative entropy by continuous real test functions, choose a test function for each point of the closed set, and apply the exponential Markov inequality using \(\mathbb E\exp(k\int g\,d\mu_k)=(\int e^g dr)^k\). Upper semicontinuity and a finite subcover complete the bound. Scalar integration on bounded intervals costs at most the interval length.

## Intermediate scales

Let \(t_k\to\infty\), \(t_k=o(\sqrt k)\). The rescaled empirical survival perturbation \(H_k=\sqrt k\,e_k/t_k\) obeys the large-deviation upper bound in uniform norm with speed \(t_k^2\) and rate \(I(h)=\frac12\int|h'|^2\) on absolutely continuous real bridges, infinity elsewhere. Here are details of the upper bound needed. At any fixed dyadic mesh, vector bin counts have the multinomial law. The scaled log moment generating functions of their centered increments converge, by the ordinary second-order Taylor expansion at zero of a finite elementary logarithm, to the quadratic form of the multinomial covariance. Chernoff bounds and finite covering on bounded sets give the finite-dimensional upper bound; its Legendre transform is precisely half the Dirichlet energy of the linear interpolant (the constant direction drops out). Exponential tightness of these vectors follows by their coordinate moment bounds.

For a mesh of \(m\) equal bins, conditional on its bin counts the observations in each bin are independent uniform samples up to the fixed count. With probability \(1-O_m(e^{-c_mk})\), every bin mass is at most \(2/m\), by the binomial Chernoff bound (using \(m\ge 2\)). The discrepancy of the empirical CDF from its endpoint linear interpolant on such a bin is its mass times a within-bin uniform empirical discrepancy. DKW and a union bound give
\[
 \Pr(\|H_k-\mathcal I_m H_k\|>\epsilon)
 \le 2m e^{-m\epsilon^2 t_k^2}+O_m(e^{-c_m k}).
\]
The use of closed or half-open empirical endpoints makes at most a jump \(1/(t_k\sqrt k)\), and fixed mesh boundaries are almost surely unoccupied. Dyadic interpolation and this exponential approximation give the asserted functional upper bound. Explicitly the finite-dimensional rate is half the integral of the squared derivative of the interpolant. Its bounded sublevels are equicontinuous by Cauchy–Schwarz, and weak lower semicontinuity of the energy identifies every uniform limit. Taking successively arbitrarily fine meshes and decreasing interpolation tolerances proves the upper bound for any closed set. This argument also supplies exponential tightness up to arbitrarily small approximation errors, without treating discontinuous empirical fluctuations as differentiable functions.

On a dyadic annulus
\[
 t_k\le \sqrt k (|z-1|+\|e_k\|_\infty)\le2t_k
\]
write \(w=\sqrt k(z-1)/t_k\). The cubic uniform analytic remainder in \(\Phi\), divided by \(t_k^2\), is \(O(t_k/\sqrt k)\). The elementary upper Laplace bound just proved yields
\[
 \limsup t_k^{-2}\log\!\left[\sqrt k\int \mathbb E\bigl(
 e^{k(B_v-H_*)}\,\boldsymbol 1_{\rm annulus}\bigr)dz\right]
 \le \sup_{1\le |w|+\|h\|_\infty\le2}(\Re Q_v(w,h)-I(h))\le-c'.
\]
Indeed \(\|h\|_\infty\le\|h'\|_2/2\) for bridges, so (2) gives a fixed \(c'>0\). Integrating the bounded variable \(w\) contributes only a factor \(O(t_k)\); the finite-dimensional covering or supremum argument is uniform in it and in converging spectral parameters. The same upper bound follows by applying the fixed mesh upper bound directly on the enlarged annulus, using the uniform Lipschitz bound for the quadratic form on the encompassing bounded ball to control interpolation. Mesoscopic estimate failure uniformly for arbitrarily large \(M\), small \(\epsilon\), and \(M\le t\le\epsilon\sqrt k\) would produce a sequence \(t_k\to\infty\), \(t_k/\sqrt k\to0\) contradicting this strict bound. Thus the contributions of dyadic shells in that range sum to \(O(\sum_{j\ge0}\exp[-c''4^j M^2])\). Larger scales were disposed of by (1). This supplies precisely the uniform tail control needed to use the original joint Taylor central limit on bounded \((\sqrt k(z-1),\sqrt k e_k)\).

## Nonzero Gaussian and winding

As in the existing lemma the quadratic form is represented by finite-variation measures in evaluation coordinates. In a finite Gaussian bridge-grid interpolation and an independent standard scalar normal \(S\), the matrix of \(B=Q(S,W_N)+S^2/2\) has uniformly bounded trace norm. The interpolant Dirichlet energy equals the Euclidean squared norm of its independent standard normal input on the \((N-1)\)-dimensional bridge subspace. Consequently (2) gives spectral upper bound \(1/2-c\) for the real part of this matrix, independent of the grid. After increasing the exponent from one to \(1+\epsilon\) for a sufficiently small \(\epsilon>0\), the real Gaussian determinants are uniformly bounded above in expectation. Indeed \(-\log(1-2(1+\epsilon)\lambda)\le C\max(\lambda,0)\) on the allowed eigenvalue range, and the positive trace is at most the trace norm. This gives uniform integrability throughout the homotopy from zero to \(B\). The complex determinants bound the absolute expectation from below by the exponential of minus the trace norm, as in the previous physical proof. Passing to the Brownian bridge gives a nonzero limit of zero winding along every closed parameter loop on which the saddle fields themselves exist.

## A scalar sufficient test for (2)

At \(z=1\) use \(s(r)=\sqrt{r(1-r)}\), \(\lambda=\beta X/J\), \(g=\beta(1/J-1)/2\), \(\rho=\Re\lambda\). For \(\|h'\|_2=1\) the bridge evaluation norm gives \(|h(r)|\le s(r)\). The first two coefficients of the relative-age perturbation along \(\theta h\) solve \(L'=-\lambda L+g h\), \(D'=-\lambda D-\beta h L/2\), initially zero. Thus their moduli are bounded by the positive scalar solutions \(L_0'=-\rho L_0+|g|s\), \(D_0'=-\rho D_0+|\beta|sL_0/2\). Expansion of \(\log(1+\theta L+\theta^2D+\cdots)\) and integration by parts of the centered empirical term give
\[
 C_H=\frac12\int[\Re(\beta/J)]_+s^2
       +\int\left(|\lambda|s L_0+D_0+L_0^2/2\right).
\]
This bounds the pure empirical real quadratic form in units \(\|h'\|_2^2\). The scalar term is \(-a w^2\), where \(a=-H''(1)/2\), and the mixed term has modulus at most \(m|w|\|h'\|_2\) for \(m=\int s|\partial_z\psi'_z|_{z=1}\) in the notation of the physical left and right proofs. Therefore \(C_H<1/2\) and \(a>m^2/[4(1/2-C_H)]\) imply (2). This test only uses the age and its first two scalar derivatives at the saddle. In particular it avoids extrapolating a uniform unweighted empirical norm controlled by the same exponent over every scalar scale.
