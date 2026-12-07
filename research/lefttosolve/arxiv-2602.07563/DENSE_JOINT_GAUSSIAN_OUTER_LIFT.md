# The joint scalar and empirical Gaussian at the physical dense saddle

This note proves the central-limit and winding step in DENSE_OUTER_SADDLE_BLUEPRINT.md, conditional on quantitative descent and physical tail bounds. It does not assert those bounds or a new unconditional zero-free region. It applies to the actual ordered-cube integral on the 2k by 2k board and uses DENSE_INDEPENDENT_GAPS_AND_CUTOFF_TAILS.md, DENSE_FINITE_CONDITIONAL_LEFT_DISK.md and DENSE_BALANCED_LIMIT_ODE.md.

Let v=2u, K be the closed left half disk |v|<=2, Re v<=0, and let Gamma be its positively oriented boundary. On the pressure branch use r=2x in [0,1], beta(r)=t_*'(r/2)/2 and T_* = integral beta. Write A_0(r)=1-r and X_0=(1+A_0)/2. The uniform probability measure on [0,1] is dr. Scalar integration after the proposed deformation is along T=zT_*, 0<z<infinity.

## A deterministic analytic functional for the empirical transform

For complex z near 1 and e in a small L-infinity ball about zero define A=A_0+e, X=(1+A)/2 and the absolutely continuous J by
\[
 J'=z\beta[X-(X-v)J],\qquad J(0)=1 .
\]
At z=1,e=0 the solution is precisely \(J_0=Y/D\) from the pressure ODE. In the original time variable \(\dot Y=XD,\ \dot D=(X-v)D\), so their quotient has this differential equation and initial value one. Here \(D=\tfrac12\exp(\int_0^t(X-v)\,dt)\) never vanishes; Y never vanishes on the verified pressure branch. Thus J_0 and beta are continuous and nonzero on the whole compact spatial/parameter domain. The saddle value admits a coherent analytic logarithm: the spatial interval is contractible, and the parameter half disk has a simply connected open thickening inside the known analytic branch.

Let \(\nu_k=k^{-1}\sum_i\delta_{r_i}\), with r_i independent real uniform labels, and \(e_k(r)=\nu_k([r,1])-A_0(r)\). For any absolutely continuous f,
\[
 \int f\,d(\nu_k-dr)=\int_0^1 f'(r)e_k(r)\,dr.
\]
For small e_k and |z-1| the exact integrand with respect to this probability law is \(\exp(k\Phi_v(z,e_k))\), with the same deterministic, parameter-independent normalization as the ordered-gap integral. The factor \(e^{-kzT_*}\) is included. An explicit extension of the logarithm to all sufficiently small complex bounded e is
\[
\begin{aligned}
 \Phi_v(z,e)={}&-zT_*+\int_0^1\log(z\beta J)\,dr\\
 &+\int_0^1e\left[\frac{\beta'}{\beta}
                +z\beta\left(\frac XJ-X+v\right)\right]dr
       -\frac z2\int_0^1\beta A(1-A)\,dr .                         \tag{1}
\end{aligned}
\]
Indeed apply the preceding integration identity to \(\log(z\beta J)\) and use the age differential equation for its spatial derivative. This includes the diagonal and the exact empirical survival, without treating complex label weights as probabilities.

Variation of constants, or the convergent exponential solution of the linear ODE, shows that J is locally Fréchet analytic in (z,e) into \(W^{1,\infty}\). The compact nonzero margins for J_0 and beta give uniform local analytic bounds for (1). At the true physical saddle,
\[
                        D\Phi_v(1,0)=0 .                             \tag{2}
\]
For clarity, first take real positive v in the pressure domain. The conditional one-site identity integrates the M-labels exactly. The remaining real marginal variational action for any probability density p of ordered labels is that of (1) with tail perturbation e and the additional entropy \(-\int p\log p\,dr\): the Jacobian density and exact integrated M factors are precisely \(\log(z\beta J)\), the pair term is the last integral in (1), and the physical outer penalty is \(-zT_*\). Its maximizer has z=1 and uniform p=1 by the verified four-field saddle. For p=1+epsilon h of mass one the derivative of the entropy is zero at epsilon=0. Consequently the first variation of (1) vanishes for all smooth real tail perturbations supported in the interior, and the scalar derivative vanishes by dilation of the physical cutoff. The linear functional in (1) is represented by an integrable kernel against e: the ODE's first variation is a Volterra integral with bounded kernel and all other occurrences of e are integrated. Vanishing on smooth interior test functions therefore gives zero on every bounded e, including empirical steps. Holomorphic continuation on the pressure branch proves (2) for complex v. The same reasoning identifies \(\Phi_*(v)=\Phi_v(1,0)\) with the analytic physical saddle action. One can also check the action value directly: at z=1, beta J_0=1/(2ED) and the time derivative of log(ED) is X-Y=(A+B-1)/2. Spatial Fubini with A=1-r gives integral log(beta J_0) minus one half integral beta A(1-A) equal to -log E(0) minus one half integral beta A B. This analytic identification and the local expansions do not use any unproved global descent of a complex contour.

## The conditional lifting theorem

Assume the following estimates on Gamma, uniformly on a finite cover if the constants vary. They are the remaining quantitative requirements, not assertions of this note.

1. The proposed contour computes the physical integral, with external normalization analytic and nowhere zero on a neighborhood of the filled half disk, and scalar factor k T_*. In the exact physical gap identity the external factor is the positive constant (product of R_s)/k!, independent of v. The branch T_* has zero winding on Gamma (in particular Re T_*>0 suffices).
2. For some rho>0, all real |z-1|<=rho and every empirical sample, the absolute value of the exact integrand divided by exp(k Re Phi_*) is at most
\[
  \exp[-ka(z-1)^2+km|z-1|\,\|e_k\|_\infty+
                       kC\|e_k\|_\infty^2],
 \quad a>0,\quad C<2,\quad m^2<4a(2-C).                              \tag{3}
\]
Here the bound applies to the integrand itself, including when the finite product vanishes. This avoids choosing a logarithm for large deviations.
The constants in 2 may also differ on the two sides of z=1: use the smaller positive completed-square scalar margin and the larger empirical exponent (still strictly below two) after completing the square separately. This preserves the same domination in both halves of the real scalar integral.

3. The integral of the expected absolute integrand over |z-1|>rho is \(o(k^{-1/2}\exp(k\Re\Phi_*))\) uniformly on Gamma. Strict exponential separation on a bounded region must be supplemented by actual integrable far-tail bounds.

Then the physical transforms have no zeros on the closed left half disk for all sufficiently large k (and not automatically for the remaining finitely many ranks). In particular no separate nonvanishing assumption about a complex Gaussian determinant is necessary.

### Taylor limit at scale k^(-1/2)

Put \(w=\sqrt{k}(z-1)\), \(W_k=\sqrt{k}e_k\), and
\[
 Q_v(w,h)=\tfrac12 D^2\Phi_v(1,0)[(w,h),(w,h)].
\]
Uniform analyticity and (2) give the exponent \(Q_v(w,W_k)+O_M(k^{-1/2})\) after subtracting \(k\Phi_*\), whenever \(|w|+\|W_k\|_\infty\le M\). The form is continuous on bounded paths in the uniform norm and continuously dependent on v. More precisely it is a bounded scalar square plus a scalar times a linear functional of h against a finite measure plus a quadratic functional of h against a finite complex measure on [0,1]^2, with uniformly bounded total variations. To verify the last, the first and second variations J_1,J_2 in the direction (w,h) solve
\[
\begin{aligned}
 J_1'={}&-\beta(X_0-v)J_1+w\beta[X_0-(X_0-v)J_0]+\tfrac12\beta h(1-J_0),\\
 J_2'={}&-\beta(X_0-v)J_2-2\beta[w(X_0-v)+h/2]J_1+w\beta h(1-J_0)
\end{aligned}
\]
with zero initial data. Variation of constants gives bounded Volterra kernels on the compact interval. Substitution into (1) produces integrated linear terms, products of integrated terms, and local multiples of \(h^2\) (diagonal measure), exactly as stated.

The uniform empirical bridge W_k converges to a Brownian bridge W, up to the immaterial choice of sign for tails. The almost surely continuous limiting paths give convergence against Q on bounded events, also along converging parameter sequences. The sharp Dvoretzky–Kiefer–Wolfowitz bound \(\Pr(\|W_k\|_\infty>t)\le2e^{-2t^2}\) makes this local expansion sufficient. In fact choose small delta>0 with \(C'=C+m^2/[4(a-\delta)]<2\). The exponent in (3) is at most \(-\delta w^2+C'\|W_k\|_\infty^2\). The product majorant gives uniformly integrable tails in both w and the empirical norm, using a slightly higher moment of the second factor. Taylor convergence, truncation, and integration thus give uniformly on Gamma the nonzero normalization times
\[
 \sqrt{k}\,T_*\,e^{k\Phi_*}\,[L(v)+o(1)],
 \qquad L(v)=\int_{\mathbb R}\mathbb E e^{Q_v(w,W)}\,dw .               \tag{4}
\]
This statement uses the tail hypothesis 3 for the part outside the central interval.

### Strict lower bound and zero winding of L

The quadratic bound
\[
 \Re Q_v(w,h)\le-aw^2+m|w|\|h\|_\infty+C\|h\|_\infty^2               \tag{5}
\]
holds for every real continuous bridge h. One justification directly from the sample form of (3) is as follows. Approximate a piecewise linear bridge h by the tails of a real probability density \(1-\epsilon h'\) relative to the uniform law; this is a probability density for small positive epsilon. At fixed epsilon approximate its continuous distribution uniformly by equal-mass empirical measures. The integrand inequality per label then passes to the limit by (1), whose logarithm is valid in this small neighborhood. If (3) is stated only almost surely for uniform labels, approximate the deterministic ordered points by nearby distinct samples in the full-measure set; the integrand is continuous in ordered coordinates and their tails converge in integral norm at such a finite list, while their sup deviation from the reference law converges. Now put \(z=1+\epsilon w\), divide the limiting logarithmic inequality by epsilon squared, and let epsilon decrease to zero using (2). Finally piecewise linear bridges are uniformly dense in continuous bridges and Q is continuous, giving (5). Equivalently the deterministic modulus proof of (3) may be applied to real probability densities directly.

Let S be an independent standard scalar normal and W_N the piecewise linear interpolation of a Brownian bridge on a uniform finite grid. Set \(B_v(S,W_N)=Q_v(S,W_N)+S^2/2\). The usual scalar Gaussian density then converts (4)'s limiting Lebesgue integral into \(\sqrt{2\pi}\mathbb E e^{B_v(S,W)}\). For \(0\le h_0\le1\), consider simultaneously the homotopy expectations \(\mathbb E e^{h_0 B_v(S,W_N)}\). The grid bridge is dominated in sup norm by the original bridge. Bound (5), the same completed-square estimate as before, and the Gaussian scalar density give an integrable joint majorant, uniformly in v,N and h_0 (use \(e^{h_0 b}\le1+e^b\) for real b). The bridge inherits the DKW tail. Thus grid expectations converge to the corresponding continuous-bridge expectations, along every convergent parameter/homotopy sequence.

For each N this is a quadratic form of independent standard real normals. Let M_N be its complex symmetric matrix, including the S^2/2 term. Its trace norm is bounded uniformly: the scalar evaluation vector has Euclidean norm one, each bridge evaluation vector has norm <=1/2, and the quadratic form above integrates the resulting rank-one matrices against uniformly bounded measures. Integrability ensures \(I-2h_0\Re M_N\) is positive definite. The standard finite Gaussian integral has modulus \(|\det(I-2h_0 M_N)|^{-1/2}\), bounded below by \(\exp(-\|M_N\|_1)\). Dominated convergence therefore gives a uniform strictly positive modulus on all of Gamma times [0,1], not merely pointwise nonvanishing. The homotopy begins with the constant expectation one. Hence \(L(v)\) has zero winding on Gamma.

After division by T_* exp(k Phi_*) and the nonzero normalizing factors, the boundary approximation in (4) is uniformly close to L and has the same winding for large k. The physical transform is holomorphic throughout a neighborhood of the closed left half disk. The argument principle, using zero winding for the analytic saddle exponential and the external nonvanishing factors, gives the asserted conditional zero count. This reduces the original dense left-physical-disk task to rigorous common estimates 1–3; it does not supply those estimates or a solution for other board shapes.
