# A two-parameter family of physical left half-disks

There exist absolute numbers \(\eta>0\) and \(K<\infty\) such that whenever \(k\ge K\), \(|m/k-2|\le\eta\) and \(|n/k-2|\le\eta\), the actual minimum matching cost satisfies
\[
 \mathbb E e^{(mn/k)u C_{k,m,n}}\ne0\qquad(\Re u\le0,\quad |u|\le1).
\]
Both ratios may vary with the integer rank. The constants are existential. The [balanced certificate](DENSE_PHYSICAL_LEFT_REPLAY.json) supplies strict uniform margins at the center of the aspect square.

## Exact rectangular integral

Write \(h=k/(n-k),\ \tau=k/m,\ \lambda=\tau h,\ v=(1+h)u\). The balanced values are \(h=1,\tau=\lambda=1/2\). Use the [rectangular reverse integral](RECTANGULAR_REAL_DIAMETER_STRIP.md). Its finite ordered-variable identity is algebraic in these parameters and holds whenever both dimensions exceed \(k\). Indeed the unscaled reverse reward is \([(n-k)\sum_i M_i+\sum_{ij}\min(U_i,M_j)]/m\), with \(M_i=\min(U_i,V_i)\). Scaling \(U,V\) by \((n-k)/k\) gives the one-site coefficient \(\tau\), pair coefficient \(\lambda/k\), and cutoff penalty \(e^{-kT}\) as in that integral. The exterior one-site coefficient of \(U_i\) is \(v-h\). The substitution and the identity use positive surpluses and hold on either side of aspect two.

For real ordered times the empirical survival is \(A_k\). Set \(X_k=\tau+\lambda A_k\). Integrating each \(V_i\), including the normalization \(v\) for the overshoot, gives \(e^{-vU_i+\int_0^{U_i} X_k}\widehat J(U_i)\) where the age satisfies \(\dot{\widehat J}=X_k-(X_k-v)\widehat J,\ \widehat J(0)=1\). This follows by splitting the one-variable integral at \(U_i\) and integrating the scalar ODE. The exterior exponential is consequently
\[
 \exp\left(-kT+k\int A_k(X_k-h)\,dt\right).
\]
On the straight real contour one can independently recover the normalizer at \(v=0\). The ordered gaps where \(s\) labels survive have rates \(R_s=k+s(h-\tau-\lambda s/k)\), equivalently \(R_s=(k+hs)(1-s/m)\). The reverse normalization, including the gap-rate factors and time rescaling, gives their product independently of the spectral mark. These rates are uniformly positive near the balanced point. Integrating out the extra terminal cutoff gap and using \(F(0)=1\) gives the same external constant \(\prod_{s=1}^k R_s/k!\) before the measure \(k\,dT\) and labeled cube integration. This constant is positive and independent of \(u\). The exact physical identity holds first for small positive \(v\), then by analytic continuation on the relevant domain. The undeformed real integral converges throughout a neighborhood of the closed spectral half-disk by age damping and the positive rates. Holomorphy of the physical transform there also follows from its exponential-path representation and its positive convergence abscissa \(u=1\).

## Pressure coordinates and stationarity

Let \(X_0=\tau+\lambda,\ Y_0=h-\lambda,\ x=\lambda r,\ 0\le r\le1\). Set \(X=X_0-x,\ Y=Y_0+y\) and solve
\[
 y=x+v f g,\quad
 f=\int_x^\lambda\frac{ds}{Y_0+y(s)},\quad
 g=\frac{y(x)}{X_0-x}-\int_0^x\frac{y(s)}{(X_0-s)^2}\,ds.
\]
This gives \(y(0)=0,\ y(\lambda)=\lambda\) on the branch below. Define \(E=X-vf,\ D=Y-vg\), and put \(\beta=\lambda/(YE)\), \(T_*=\int_0^1\beta\,dr\). At the balanced point these equations are precisely the certified [fixed-interval pressure equation](DENSE_LIMIT_LEFT_HALF_DISK.md).

Here are details ensuring a regular branch on a common parameter neighborhood. Write \(w=x(\lambda-x)\) and use the fixed coordinate \(r=x/\lambda\) with unknown \((y-x)/w\). Split the linear multiplication term \(v f_0(y-x)/X\) off the fixed-point equation, with \(f_0=\int_x^\lambda (Y_0+s)^{-1}ds,\ g_0=\int_0^x(X_0-s)^{-1}ds\). The resulting preconditioned map is exactly the map in the balanced proof with the new endpoints and denominators. After division by \(w\), every apparent endpoint quotient of an integral is a continuous average, obtained by \(s=tx\) or \(s=x+t(\lambda-x)\), \(0\le t\le1\). Changes of parameters and of the input therefore give continuous changes of the map and its derivative in operator norm, uniformly on the closed norm-four ball. In particular the elementary upper bounds for ball invariance and its Lipschitz constant vary continuously. At the center both are strict, as are the lower bounds on the denominators. Compactness of the closed spectral half-disk gives a common neighborhood of ratios and of the spectral set on which the analytic contraction still works. Continuous endpoint extensions can be used throughout by starting its iterates at zero. The strictly nonzero \(Y,E,D\) persist by compactness. At the balanced center \(Y,E\) are nonzero by the pressure certificate and \(D\) is nonzero by its scalar differential equation and initial value. The fixed point is continuously differentiable in \(x\), since isolating \(y(1-vf/X)\) leaves a differentiable right side and \(E/X\ne0\).

Write dots for differentiation in time \(dt=\beta\,dr\). Differentiation gives \(g'=y'/X\) with primes in \(x\), and \(y'=XD/(YE)\). Thus
\[
 \dot X=-YE,\qquad \dot Y=XD,\qquad \dot E=(v-Y)E,\qquad \dot D=(X-v)D.
\]
The first and last conditions needed for the age are \(D(0)=Y(0)\), \(E(T_*)=X(T_*)=\tau\). For the uniform labels \(A=1-r\) the age is \(J=Y/D\). In the \(r\)-variable define the backward response \(Z(r)=\int_r^1\exp[-\int_r^s(X-v)\beta]\,ds/J(s)\). Since \(D\) transports by \(X-v\), one has \(Z=Df/\lambda\). The identity \(vfg=X+Y-\tau-h\) is valid also at zero.

These identities directly cancel both first variations. For scalar contour density \(b\) and an empirical survival error \(e=A_k-A\), the local analytic action is the logarithm of the exact integrand divided by \(k\), extended using empirical integration by parts. Its terms are \(-\int b+\int\log(b\widehat J)\), the integration-by-parts term \(\int e(\log(b\widehat J))'\), and \(\int b(A+e)(\tau+\lambda(A+e)-h)\). At \(e=0,b=\beta\), the coefficient of \(e\) is
\[
 (\log(\beta J))'+\beta[X-h+\lambda A+\lambda(1-J)Z].
\]
Dividing by \(\beta\) gives \(Y-X+X-h+\lambda A+(D-Y)f=0\). For a variation of \(b\), the coefficient under the integral is
\[
 -1+1/\beta+A(X-h)+Z[X-(X-v)J].
\]
Multiplying by \(\lambda\) and substituting the preceding identities gives
\(-\lambda+YE+(X-\tau)(X-h)-Xvfg+Y(X-E)=0\), using \(\lambda=\tau h\). This works for the global scalar dilation \(b=z\beta\) in particular. It establishes stationarity for each perturbed aspect directly.

## Persistence of descent, tail control and winding

Use the entire ordered-coordinate deformation from the [balanced physical proof](DENSE_PHYSICAL_LEFT_HALF_DISK.md) with \(b=z\beta\), real \(z>0\). The spectral boundary is fixed in \(u\); hence \(v=(1+h)u\) moves continuously with the aspect. The two sectors \(\Re T_*>0\) and \(\min_{a\in[\tau,\tau+\lambda]}\Re[(a-v)T_*]>0\) and the curved-sector damping and positive \(\Re\beta\) hold with strict uniform margins at the reference shape. The rotation on straight inner rays also includes the new linear exterior term below. By taking the shape close enough, its radial growth coefficient is smaller than the lower bound for the scalar cutoff decay on the whole connecting sector. This supplies a common closed contour deformation.

Put \(d=h-\tau-\lambda\); the exterior contribution is
\(-\int b[d A_k+\lambda A_k(1-A_k)]\). In the central estimates the coefficient of \(e\) is included in the field above. The exterior quadratic coefficient is \(\lambda\Re b\). The factors \(1/2\) that come from response of \(X\) to \(e\) in the age and adjoint estimates are now \(\lambda\). The inequality for the modulus of \(1+t\) retains its coefficient \(1/2\). Explicitly, with \(K\) the damped age kernel, use \(B=\lambda\int K|b(1-J)|\), \(D_1=\lambda\int K|b|B\) and
\[
 C=\lambda\int(\Re b)_++\lambda\int[\Re(b(1-J)/J)]_+
 +\int |b|X B/|J|^2+\sup(D_1/|J|+B^2/(2|J|^2)).
\]
Here \(X\) is real and positive along the fixed \(r\)-interval. The linear field derivative has the same formula as the first variation above at general \(z\), with \((\log(bJ))'\), the corresponding age, and its adjoint. The scalar curvature is still \(-1/z^2+\int\Re(J_{zz}/J-(J_z/J)^2)\). On both closed scalar windows of the balanced certificate, all these bounds and their \(z\)-derivatives where required depend continuously on the aspect, spectral parameter, and scalar. This follows from the explicit Volterra kernels, positive denominator margins and compact integration intervals. Suprema, minima and absolute values in the one-sided estimates preserve continuity on these compact parameter sets. The strictly positive Gaussian margins, together with stationarity, imply the same two-sided empirical Gaussian domination with uniform slack.

On the compact tail windows choose comparison hazard \(c=\tau+\lambda/2\) and use the bound \(|X_k-c|\le\lambda/2\) in the age comparison. The matched-pair exponent for odd ranks becomes \(-\lambda|\Delta\Re t|\), with its usual \(1-1/k\) multiplier for even ranks. The extra exterior term costs at most \(e^{k |d|z\int|\beta|}\). The upper tail rate and the true saddle real action vary continuously on these compact windows. The strict tail margin at the balanced point therefore persists. At \(z\le1/16\), the age bound is \(1+z(\tau+\lambda)\int|\beta|\). At \(z\ge16\) it is \(1+(\tau+\lambda)\sup|\beta|/\inf_{a,r}\Re((a-v)\beta(r))\). The extra linear penalty changes the remote-tail rate by at most \(|d|z\int|\beta|\). The strict endpoint comparisons and the negative derivative bound at the large end persist and give integrable tails. The finite-rank pair corrections on compact scales remain bounded uniformly after multiplication by \(k\).

The hypotheses of the [joint scalar and empirical Gaussian argument](DENSE_JOINT_GAUSSIAN_OUTER_LIFT.md) now hold with uniform estimates on a closed rectangle of aspect ratios. Its Taylor remainder, empirical-bridge domination, trace-norm bound and determinant homotopy also hold uniformly there. Indeed the linear ODE and its first two variations have continuous bounded Volterra kernels on these compact parameters; the change of \(\lambda\) only multiplies the linear dependence on \(e\) by a bounded constant. The physical normalization divided out in the boundary comparison is positive and independent of the spectral variable, except for \(T_*\) and the single-valued saddle exponential, each of zero winding. The argument principle yields the stated common \(K\). No new numerical value for \(\eta\) or \(K\) enters the assertion.
