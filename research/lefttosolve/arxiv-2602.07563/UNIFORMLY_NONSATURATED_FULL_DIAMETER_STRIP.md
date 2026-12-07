# A rank-independent strip along the full real diameter at every positive surplus fraction

For each \(\epsilon>0\) there is \(r_\epsilon>0\) such that for all ranks and dimensions with \(m,n\ge(1+\epsilon)k\),
\[
  |u|<1,\quad |\Im u|\le r_\epsilon
  \quad\Longrightarrow\quad
  \mathbb E\exp((mn/k)uC_{k,m,n})\ne0 .
\]
Here \(C_{k,m,n}\) is the minimum cost of a size-\(k\) matching with independent unit exponential entries. The width is independent of the rank and of both dimensions. Its value may depend on the common lower surplus fraction. The argument also gives a fixed complex neighborhood of every compact interval of negative real marks when both shapes stay in a compact subset of \((1,\infty)^2\).

The [positive fixed strip](UNIFORMLY_NONSATURATED_POSITIVE_FIXED_STRIP.md) gives the positive half and proves the general empirical lifting argument. The new step is uniqueness and nondegeneracy at every negative real reference. A positive weight gives an exact contraction of the linearized *pressure equation* even though the negative-mark physical energy need not be concave in its quantile.

## Exact real integral and existence of a regular maximizer

Fix \(h=k/(n-k)>0,\ 0<\tau=k/m<1,\ \lambda=\tau h,\ v=(1+h)u<0\) real. In the [ordered rectangular age integral](DENSE_NEARBY_RECTANGLES_PHYSICAL_LEFT.md), give the labels a probability \(\mu\) on physical times \([0,T]\). Put \(M_\mu(t)=\int\min(s,t)d\mu(s)\), \(X_\mu(t)=\tau+\lambda\mu([t,T])\), and \(B_\mu(t)=(\tau-v)t+\lambda M_\mu(t)\). The one-site factor after the exterior \(e^{(v-h)t}\) is
\[
 K_\mu(t)=e^{B_\mu(t)}+v\int_0^t e^{B_\mu(s)}ds
         =1+\int_0^t X_\mu(s)e^{B_\mu(s)}ds\ge1.
\]
The second expression follows by integration by parts since \(B'_\mu=X_\mu-v\) almost everywhere. This is the true age factor multiplied by its linear integrating factor. It applies to empirical as well as continuous measures, without integrating a negative exponential rate over a half-line.

The real objective is \(-T+(v-h)\int t\,d\mu+\int\log K_\mu(t)d\mu(t)+H(\mu)\) with Lebesgue entropy \(H\). It attains its maximum in a compact subset of \(0<T<\infty\). Indeed the real age is the expectation of \(e^{v\,\mathrm{age}}\) for a nonnegative age and is at most one. The exterior after removing this factor is \(-T+\int_0^T A_\mu(X_\mu-h)\,dt\), \(A_\mu=\mu([t,T])\). Using \(H(\mu)\le\log T\) yields the upper bound \(\log T -T[1-\max(0,\tau+\lambda-h)]\), whose bracket is positive. Weak continuity of the first expression for \(K_\mu\) and entropy upper semicontinuity give existence on the compact interval. An optimizer at any fixed cutoff has positive bounded Lipschitz density: the first variation excluding entropy tests a bounded Lipschitz function of the inserted spatial point. This follows from the first formula for \(K_\mu\) and its positive lower bound, because the inner dependence on that point enters through the Lipschitz kernel \(\min(s,t)\). The Gibbs-density comparison of the positive proof then applies. Thus every maximizing physical quantile \(q(r)\) has \(q(0)=0,\ q(1)=T\), with positive Lipschitz slope \(p=q'\) bounded away from zero.

## Recovering the pressure fields from the physical stationary point

Use \(0\le r\le1,\ X(r)=\tau+\lambda(1-r),\ a=X-v,\ d=(1+h(1-r))(1-\tau(1-r))\). At the quantile let
\[
 A(r)=\int_0^r a p,\qquad K(r)=1+\int_0^r X p e^{A}.
\]
These agree with \(B_\mu(q(r)),K_\mu(q(r))\) at the uniform quantile labels. The physical objective is exactly
\[
 {\cal P}(p)=\int\log p-q(1)+(v-h)\int q+\int\log K .
\]
Its Euler residual is
\[
 R(s)=1/p(s)-d(s)-[(X(s)-v)K(s)-X(s)e^{A(s)}]\int_s^1 K(r)^{-1}\,dr .
\]
For example, a unit variation in \(p(s)\) contributes \(X(s)e^{A(s)}+(X(s)-v)(K(r)-K(s))\) to the derivative density of \(K(r)\) for \(r\ge s\), by differentiating the two Volterra integrals. Substitution gives exactly \(D{\cal P}(\dot p)=\int R\dot p\). Stationary quantiles have \(R=0\).

For any positive regular \(p\) define
\[
 D=h e^A/K(1),\quad Y=hK/K(1),\quad f(r)=\lambda\int_r^1 Y(s)^{-1}\,ds,\quad
 E=X-v f,\quad H=Y-(Y-D)f-h+\lambda(1-r).
\]
Here \(Y(1)=h,\ Y'=pXD,\ D'=p(X-v)D,\ f'=-\lambda/Y,\ H(1)=0\). The identity \(\lambda d=X[h-\lambda(1-r)]\) gives
\[
 \lambda/p=YE-XH+\lambda R,\qquad
 H'=pXD H/Y-\lambda pD R/Y .
\]
Indeed direct differentiation of \(H\) gives \(pDE-\lambda D/Y\), which yields the second identity by the first. If \(R=0\), terminal-value uniqueness for this scalar homogeneous equation implies \(H=0\) and \(p=\lambda/(YE)\). Also \(Y(0)=D(0)=h-\lambda=:Y_0>0\).

In the spatial coordinate \(x=\lambda r\) write \(X=X_0-x,\ X_0=\tau+\lambda,\ y=Y-Y_0\). Then \(g' = y'/X\), \(g(0)=0\), defines \(g\), and \(Y-D=v g\) follows from the two evolution equations (with derivatives in \(x\) after reparametrization). All real stationary maximizers solve
\[
 y=x+vfg,\quad f(x)=\int_x^\lambda\frac{ds}{Y(s)},\quad
 g(x)=\frac{y(x)}{X(x)}-\int_0^x\frac{y(s)}{X(s)^2}\,ds .
\]
They have \(Y>0,\ g\ge0\), since \(y'>0\).

## A positive weight for every negative mark

Write \(b=-v>0\). For two such solutions put \(\delta=y_1-y_2\). Their difference solves exactly
\[
 (1+b f_1/X)\delta
   = b g_2\int_x^\lambda\frac{\delta}{Y_1Y_2}
        +b f_1\int_0^x\frac{\delta}{X^2}.
\]
All coefficients on the right are nonnegative. Apply the right-hand operator to the weight \(Y_2\). Its first integral becomes \(f_1\); integration by parts gives \(\int_0^x Y_2/X^2=Y_2/X-Y_0/X_0-g_2\). The right side on that weight is consequently \(b f_1(Y_2/X-Y_0/X_0)\). The left side on the same weight exceeds it by the strictly positive amount
\[
                           Y_2+b f_1 Y_0/X_0 .
\]
Compactness of the spatial interval shows that division by \(1+b f_1/X\) gives an operator of norm strictly less than one in the weighted uniform norm \(\sup|\delta|/Y_2\). Hence \(\delta=0\). The stationary positive quantile is unique, since \(p=\lambda/(YE)\). In particular the real variational maximizer is unique. With \(Y_1=Y_2\) the identical argument rules out any kernel for the linearized pressure equation at that saddle.

For the Hessian of the physical objective, suppose \(DR(\dot p)=0\) for a continuous variation. The formulas defining \(H,Y,D,f,E\) apply to arbitrary nearby slopes; at a stationary point differentiating the scalar equation for \(H\) gives a homogeneous terminal-value equation for \(\dot H\). Thus \(\dot H=0\) and \(\dot Y(0)=0\). Differentiating \(Y-D=v\int_0^x Y'/X\) with zero initial difference (an identity for every such perturbed slope) and \(\dot H=0\) gives just the linearized pressure equation for \(\dot Y\). The weight estimate forces \(\dot Y=0\); then \(\dot f=\dot E=0\) and the derivative of \(\lambda/p=YE-XH+\lambda R\) forces \(\dot p=0\).

More explicitly \(DR\) is multiplication by \(-1/p^2\) plus a compact integral operator on \(C[0,1]\), and also on \(L^2[0,1]\). Indeed \(\dot A=\int a\dot p\) maps bounded \(L^2\) sets into uniformly bounded equicontinuous functions, and \(\dot K=\int Xe^A(\dot p+p\dot A)\) has the same property; subsequent algebra and integrations in \(R\) retain it. An \(L^2\) kernel vector is consequently continuous. The Hessian is symmetric and negative semidefinite by maximality on continuous variations and density. With the essential spectrum of its multiplication part separated from zero, absence of a kernel gives
\[
                       D^2{\cal P}(\dot p,\dot p)\le-c\|\dot p\|_2^2
\]
for some \(c>0\) at this reference. Equivalently apply the compact spectral theorem after conjugating the Hessian by multiplication by \(p\). Its \(C[0,1]\) derivative is likewise invertible by the Fredholm alternative. The analytic implicit function theorem for \(R=0\) yields a complex stationary branch about the reference. The integral formulas show that \(p\) on this branch is also \(C^1\) in space. For real nearby parameters the branch stays positive, agrees with the unique real maximizer by the weight argument, and has the same exact reparametrization.

## From stationary curvature to a fixed physical neighborhood

Use the joint scalar and uniform-label lifting proof in [the positive fixed strip](UNIFORMLY_NONSATURATED_POSITIVE_FIXED_STRIP.md). For clarity, on the label contour \(zq(r)\) the normalized site is
\[
 K_{\nu,z}(r)=1+\int_0^r z q'(t)[\tau+\lambda\nu([t,1])]
   \exp\{z[(\tau-v)q(t)+\lambda\int q(\min(a,t))d\nu(a)]\}\,dt .
\]
This is exact by ordered integration and includes label atoms. It stays uniformly away from zero on bounded scalar intervals for small complex perturbations of the reference. Every term at the real reference is positive; comparison of the site integrals pointwise bounds the modulus of the perturbed scalar integrand by the real one times \(e^{C\delta k(1+z)}\) when the parameters move by \(\delta\). Hence the physical integral is holomorphic on the neighborhood and the real identity continues there, with integrable uniformly separated extreme tails. For compact weak-measure limits the survival functions converge in \(L^1\), giving uniform convergence of the site integrals. Integration by parts against the empirical measure gives the same analytic local action in the uniform survival error, including its cubic remainder and finite-measure quadratic form.

The real maximizer and vanishing first variations are now established. In the scalar and bridge directions \(w,H_1\) the first physical quantile variation is \(g=wq+q'H_1\). Its slope controls \(|w|+\|H_1'\|_2\) by the endpoint and positive regularity of \(q'\). The quantitative negative Hessian in \(\dot p=g'\) thus gives precisely the strict joint Cameron–Martin Hessian inequality after adding the relative label-entropy Hessian. All remaining ingredients of the positive proof apply: the weak compactness gap outside a neighborhood of the unique maximizing pair, its persistence down to small CDF errors by Hellinger compactness and entropy duality, and the moderate-deviation/finite Gaussian determinant lemma. The physical saddle asymptotic has a nonzero prefactor uniformly on a sufficiently small complex disk about each negative real reference. It follows that sufficiently large integer ranks are zero-free there.

Finally, the [long-side theorem](UNIFORM_NONSATURATED_LINEAR_DISK.md) reduces all remaining shapes with \(m,n\ge(1+\epsilon)k\) to a compact subset of \((1,\infty)^2\). The [fixed origin disk on these shapes](FINITE_HORIZON_INVERSE_LOG_DISK.md) covers a uniform neighborhood of zero. Cover the remaining compact negative segment through \(-1\), including its compact shape set, by finitely many of the neighborhoods above. The finitely many smaller ranks on bounded shapes add only finitely many boards, each strictly positive on the negative real segment. Combine with the positive fixed strip and shrink the common width at their overlap. This proves the assertion through the full real diameter. Fully saturated limits and complex marks farther from the diameter remain part of the unrestricted problem.
