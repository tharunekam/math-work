# Strict curvature of the singly saturated negative saddle

Fix $0<\tau<1$, $c=1-\tau$, and $0<B\le1$. In the scaled time and uniform label coordinate $0\le r<1$ take the real stationary profile of [the singular pressure proof](SINGLY_SATURATED_NEGATIVE_PRESSURE.md). Write $X(r)=\tau(1-r)$, $a=X+B$, $p=Q'$, and $W=c+w(\tau r)$. There is a constant $g(\tau,B)>0$ such that the limiting physical quantile Hessian in relative slope directions satisfies
\[
        D^2\mathcal P[pb,pb]\le-g(\tau,B)\int_0^1 |b|^2\,dr .                    \tag{1}
\]
Here the Hessian first acts on bounded variations supported short of $r=1$, and (1) is for its continuous quadratic-form extension to real $L^2(0,1)$. The bound also holds for the Hermitian extension. This gives a gap at each fixed parameter, including $B=1$. It supplies the real curvature ingredient of a saddle argument. A complex finite-rank asymptotic needs control of the empirical integral as well.

## The compact part of the Hessian

Set $A(r)=\int_0^r a p$ and $K(r)=1+\int_0^r X p e^A$. The physical functional up to a parameter-independent constant is $\int\log p-(1+B)\int(1-r)p+\int\log K$, initially used here only for variations with bounded support away from one. Before saturation use $X_h=\tau(1-r)+\tau/h$, $a_h=X_h+B$, and include the linear endpoint cost $-\int p/h$. The finite real maximizers converge on compact subintervals to $p$, by the pressure formulas. The scaled $K_h=W_h/c$ converge locally to $K=W/c$, hence $K(1)=1/c$. If $l=1-r$, the uniform real endpoint estimate for $w$ gives $W=1+O(l^\theta)$ and $f/X=1+O(l^\theta)$, $\theta=c/(c+2)>0$, with $f=\tau\int_r^1 W^{-1}$. Thus
\[
 p=\tau/[W(X+Bf)]=[(1+B)l]^{-1}(1+O(l^\theta)),\qquad
 e^{A(r)}\le C l^{-\beta},\quad \beta=B/(1+B)\le1/2 .                       \tag{2}
\]
The last estimate follows by integrating $a p=\beta/l+O(l^{\theta-1}+1)$.

At fixed $r<1$, let $\mu_r$ put mass $1-d(0)$ at zero, density $-d'(z)$ on $(0,r)$ and mass $d(r)$ at $r$, with $d=X/(X+B)$. Then $K(r)=\int e^{A(z)}d\mu_r(z)$ by parts, and $\eta_r(dz)=e^{A(z)}\mu_r(dz)/K(r)$ is a probability. For $0<s\le r$, the bare mass at or beyond $s$ is $d(s)$. Hence
\[
 \eta_r([s,r])\le C(1-s)(1-r)^{-\beta}.                                \tag{3}
\]
Define $Tb(r,z)$ as the centered value of $\int_0^z ap b$ under $\eta_r$. For compactly supported bounded $b$ direct differentiation gives the Hessian $-\|b\|_2^2+\|Tb\|_{L^2(dr\,\eta_r)}^2$. Its integral kernel is $a(s)p(s)[\mathbf1_{z\ge s}-\eta_r([s,r])]$ at $s\le r$, zero elsewhere. The Hilbert–Schmidt square is bounded by
\[
 \int_0^1 (ap)^2\int_s^1 \eta_r([s,r])\,dr\,ds
       \le C\int_0^1 (1-s)^{-\beta}\,ds <\infty .                         \tag{4}
\]
This proves compactness and extension to $L^2$. The limiting Hessian is nonpositive. Indeed, for fixed bounded compactly supported $b$, the finite-$h$ Hessians in relative directions $p_h b$ have the same negative identity plus the conditional variances defined using $X_h,a_h,p_h$. They are nonpositive by maximality. For every $r<1$ those variances converge by compact convergence, and the integrated scores $\int_0^z a_h p_h b$ are bounded uniformly in $h,z$ by the support restriction. Dominated convergence gives nonpositivity in the limit, and density gives it on $L^2$.

## Excluding a null vector at the singular endpoint

Let $b=T^*Tb$. The indicator-variance bound (3) and Cauchy–Schwarz in $(r,z)$ imply, for any $f\in L^2(dr\,\eta_r)$,
\[
 |T^*f(s)|\le a(s)p(s)\left(\int_s^1\eta_r([s,r])dr\right)^{1/2}\|f\|
       \le C(1-s)^{-\beta/2}\|f\| .                                       \tag{5}
\]
Thus the kernel vector has this pointwise bound almost everywhere. Define the linear variations for $\dot p=pb$ by the Volterra rules $\dot A=\int_0^r apb$, $\dot K=\int_0^r Xpe^A(b+\dot A)$. They satisfy $\dot A=O(l^{-\beta/2})$ and $\dot K$ has a continuous terminal value, since its defining integrand is $O(l^{-3\beta/2})$ with $3\beta/2\le3/4$. These estimates also dominate the linear variations of cutoffs $b\mathbf1_{r\le1-\epsilon}$, which converge to the indicated variations. On each compact subinterval the cutoffs are bounded by (5).

Put $D=e^A/K(1)$, $W=K/K(1)$, $f=\tau\int_r^1 W^{-1}$, $E=X+Bf$, and
\[
 H=W-(W-D)f-1+X,
 \qquad R=1/p-(1-r)(1-X)-[aK-Xe^A]\int_r^1 K^{-1} .
\]
The residual $R$ is the first derivative of the physical functional against $\dot p$. To check the site derivative, a unit slope variation at $s$ has derivative density $X(s)e^{A(s)}+a(s)(K(r)-K(s))$ in $K(r)$ for $r\ge s$. The linear external cost contributes $-(1+B)(1-s)$, giving the displayed $R$. At the stationary profile $R=H=0$ by passage from finite $h$ on each compact subinterval in the formulas of the real-diameter stationary proof. Equivalently $R=0$ follows by passage from the finite first derivative using $K_h=W_h/c$, and the following scalar terminal identity gives $H=0$. For general endpoint-integrable profiles obeying the displayed definitions, direct algebra and differentiation give
\[
 \tau/p=WE-XH+\tau R,
 \qquad H'=pXD H/W-\tau pD R/W .                                          \tag{6}
\]
The second equality follows from $H'=pDE-\tau D/W$ and the first. At the stationary reference $H(1)=0$ because $Df=O(l^{1-\beta})$ and $W(1)=1$; the coefficient $pXD/W=O(l^{-\beta})$ is integrable through one.

For the putative null vector, $\dot R=0$ almost everywhere. To justify this directly, test the Hessian against $p\psi$ with $\psi$ bounded and compactly supported. First truncate $b$ before the endpoint, where ordinary differentiation gives $D^2\mathcal P[pb_{\epsilon},p\psi]=\int p\psi\,\dot R_\epsilon$. In this differentiation nonlinear variations beyond the support change $A$ by a constant and preserve finiteness of $K(1)$. On removing the cutoff the Hessian converges by (4), and the residual variations converge locally in $L^1$ by (2),(5) and the globally dominated integral for $\dot K$. This proves the asserted residual equation for every such test. It avoids assuming the nonlinear perturbed slope $p(1+tb)$ has a finite terminal $K$ for an unbounded $b$.

Differentiate the normalized fields by the quotient rules using $\dot K(1)$. Then $\dot W$ is continuous through one with $\dot W(1)=0$, $\dot f=O(l)$, and $\dot D=O(l^{-3\beta/2})$. In particular $\dot H(1)=0$. The linearized second equation in (6), valid locally for the locally absolutely continuous fields and almost everywhere in the slope, reads $\dot H'=pXD\dot H/W$. The integrable coefficient and the zero terminal value force $\dot H=0$. At $r=0$ we have $W(0)=D(0)$ also for their variations. Evaluating $\dot H(0)=0$ gives $\dot W(0)=0$.

Finally $(W-D)'=-BpD=-B W'/X$ is an identity before linearization. In the spatial coordinate $x=\tau r$ its linearization and $\dot W(0)=0$ give
\[
 \dot W-\dot D=-B\left[\frac{\dot W(x)}{\tau-x}-\int_0^x\frac{\dot W(s)}{(\tau-s)^2}ds\right]=-B\dot g .
\]
The identities $W-D=-Bg$ and $\dot H=0$ now read $\dot W=-B(f\dot g+g\dot f)$. This is exactly the linearized singular pressure equation on $C[0,\tau]$; the singular endpoint is interpreted by the continuous products in the pressure proof. Its weighted contraction forces $\dot W=0$. Hence $\dot f=\dot E=0$, and the first equation in (6) gives $\dot p=0$. This excludes a nonzero $L^2$ null vector. By compactness of $T^*T$, its norm is strictly below one, proving (1).
