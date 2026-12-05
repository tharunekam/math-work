# The logarithmic first-pole layer of the balanced limiting pressure

Consider the 2k-by-2k family, v=2u, and the limiting pressure germ Q of DENSE_BALANCED_LIMIT_ODE.md and DENSE_LIMIT_INTEGRAL_EQUATION.md. Put δ=2−v, d=v−1, and W=Log(1/δ) with the principal logarithm. For every fixed θ<π there is an η>0 such that Q has a holomorphic continuation to
\[
          0<|\delta|<\eta,\qquad |\arg\delta|<\theta .
\]
The following estimates hold uniformly on every such closed subsector as δ→0 (one may work in a slightly larger sector). There is a four-field saddle on the straight complex-time segment from 0 to T, with the same endpoint data as the real physical saddle, and
\[
 T=\frac{W+\log W}{d}+o(1),\qquad
 E(0)\sim\frac{\delta}{2\sqrt e\,W},\qquad
 Q'(2-\delta)=W+\log W-\tfrac32+o(1).                         \tag{1}
\]
In particular the pressure has a finite limiting value Q(2) there and
\[
 Q(2)-Q(2-\delta)=\delta\{W+\log W-\tfrac12+o(1)\}.
\]
This sector contains the nearby upper and lower natural circular boundary if θ>π/2. It describes the time-parametrized limiting saddle. It does not assume an inversion of its complex quantile path onto a fixed straight spatial interval, or establish a steepest-descent contour for finite boards.

## A two-ended contraction with the terminal time free

Write a=1−Y and x=1−X. For now take large T with L=Re T>0 and |Im T| bounded, and d close to 1. Integrals are along the straight segment. Use E(T)=D(0)=1/2 and x(0)=a(T)=0 to express the remaining equations exactly:
\[
\begin{aligned}
 E(t)&=\tfrac12\exp\{-d(T-t)-\int_t^T a\},&
 D(t)&=\tfrac12\exp\{-dt-\int_0^t x\},\\
 x(t)&=\int_0^t(1-a(s))E(s)\,ds,&
 a(t)&=\int_t^T(1-x(s))D(s)\,ds.                                  \tag{2}
\end{aligned}
\]
Differentiation recovers \(\dot X=-YE,\ \dot Y=XD,\ \dot E=(v-Y)E,\ \dot D=(X-v)D\). No monotonicity or reality is used here.

Put ω=T/L, κ=Re(dω), and t=ωs for 0≤s≤L. Thus ω→1 and κ→1, uniformly for bounded Im T and d→1. On pairs of continuous functions use
\[
 \|(a,x)\|=\max\{\sup_s e^{\kappa s/2}|a(\omega s)|,
                     \sup_s e^{\kappa(L-s)/2}|x(\omega s)|\}.
\]
Substitute the first line of (2) into the second to obtain a map on the closed norm-one ball. At zero its norm is at most |ω|/(2κ). Its Lipschitz constant is at most \(C e^{-\kappa L/2}\), with an absolute C once κ and |ω| are sufficiently close to 1. Indeed on the ball \(|\int_0^{\omega s}x|\le (2|\omega|/\kappa)e^{-\kappa(L-s)/2}\), with the same bound times the norm of the difference for perturbations. The derivative of \((1-x)\exp(-\int x)\) in a unit direction is bounded by \(C_0 e^{-\kappa(L-s)/2}\). For the backward map the weighted integral bound is therefore a constant times
\[
 e^{\kappa t'/2}\int_{t'}^L e^{-\kappa s}e^{-\kappa(L-s)/2}ds
 \le(2/\kappa)e^{-\kappa L/2},\qquad 0\le t'\le L.
\]
The forward map has the reverse estimate. The map is thus a strict contraction into the ball for L sufficiently large. Its unique solution depends holomorphically on (d,T). To see holomorphy on a fixed function space write t=rT, 0≤r≤1, and iterate (2) from zero. Every iterate is holomorphic and the convergence is locally uniform in the ordinary supremum norm by the displayed uniform contractions.

The pair \((x(T-t),a(T-t))\), in the order \((a,x)\), satisfies the same equations by time reversal and has the same norm. Hence x(T)=a(0)=m. Enforcing the single scalar equation m=1/2 imposes both remaining physical endpoint data.

## Uniform terminal residual

The bounds above inserted in (2) improve the solution bounds to
\[
 |a(\omega s)|\le C e^{-\kappa s},\qquad
 |x(\omega s)|\le C e^{-\kappa(L-s)} .                             \tag{3}
\]
Indeed the exponential of either integral in (2) is bounded by a constant, and |1−a|, |1−x| are bounded. In particular the fields near the left endpoint obey, uniformly for bounded s,
\[
 D(\omega s)\to\tfrac12e^{-s},\qquad
 a(\omega s)\to\tfrac12e^{-s}.
\]
For the second limit use the backward integral in (2), dominated by \(Ce^{-\kappa s}\); the right endpoint obeys the reversed limits. Consequently \(\int_0^T a\to1/2,\ \int_0^T x\to1/2,\ \int_0^T ax=o(1)\), where the last bound is \(O(Le^{-\kappa L})\). In particular X and Y stay nonzero along this time segment for all sufficiently large L: on bounded endpoint intervals the limiting profiles are at least 1/2, and (3) handles their complements. E and D are nonzero by their exponential formulas.

Put q=exp(−dT), ε=E(0). Then \(\varepsilon/q\to 1/(2\sqrt e)\). On the middle fraction \(cL\le s\le(1-c)L\), for any fixed \(0<c<1/2\),
\[
 ED/q=\tfrac14\exp(-\int_0^t x-\int_t^T a)\to\tfrac14,
 \qquad a(t)/D(t)\to1
\]
uniformly. For the latter divide the backward integral by D(t) to obtain
\[
 \omega\int_0^{L-s}(1-x(\omega(s+z)))
 \exp\{-d\omega z-\int_{\omega s}^{\omega(s+z)}x\}\,dz.
\]
The integrand converges to \(e^{-z}\) uniformly in the middle fraction for bounded z, and is bounded by an integrable \(Ce^{-\kappa z}\) for every s. This also bounds a/D uniformly on the whole segment, while ED/q is likewise uniformly bounded. First discard endpoint fractions of length cL, then let c decrease to zero. It follows that
\[
        \frac1{Tq}\int_0^T aE\,dt\longrightarrow\frac14 .           \tag{4}
\]
All these limits are uniform as d→1 and Re T→∞, with |Im T| uniformly bounded; the displayed estimates hold for complex d and T.

Finally \(d\int E=1/2-\varepsilon-\int aE\) by the E equation and \(m=\int(1-a)E\). The exact endpoint residual is
\[
        2d(m-1/2)=\delta-2\varepsilon-2v\int_0^T aE
                  =\delta-T e^{-dT}(1+o(1)).                         \tag{5}
\]

## Solving for T and identifying the physical branch

Set \(T_0=(W+\log W)/d\), using the principal logarithm of W. On the sector under consideration \(\Re T_0\to\infty\) and \(|\Im T_0|\) is bounded. Uniformly for bounded w,
\[
 \frac{(T_0+w)e^{-d(T_0+w)}}{\delta}
 =\frac{T_0+w}{W}\,e^{-dw}\longrightarrow e^{-w}.
\]
On any fixed circle |w|=r, 0<r<1/2, (5) divided by δ is uniformly close to \(1-e^{-w}\). Rouché's theorem gives exactly one zero, counted with multiplicity, in the disk. It is simple, hence gives a holomorphic T(δ) by the analytic implicit function theorem; local choices coincide by the uniqueness inside the moving disk. Repeating the estimate at smaller fixed r gives T=T₀+o(1). Formula (5) now gives q∼δ/T, proving the ε estimate in (1).

For real δ↓0 the existing positive pressure maximizer has the same four-field equations with 0≤a,x≤1/2 and E,D>0. Its ε satisfies \(\varepsilon=1-vf(0)\le1-v/2=\delta/2\) because \(f(0)=\int_0^{1/2}1/Y\ge1/2\). On its real segment \(D(t)\le e^{-dt}/2,\ E(t)\le e^{-d(T-t)}/2\), and (2) gives the associated decays for a,x with coefficient 1/(2d). Thus \(T\to\infty\) from \(1/2=\varepsilon e^{dT+\int a}\) and the boundedness of \(\int a\). It lies in the norm-one contraction ball for d close enough to 1. Equation (5) forces \(dT=W+\log T+o(1)\), whence \(T/W\to1\) and \(T=T_0+o(1)\). It is the very root selected above. This identifies the analytic continuation with the real physical pressure. The fixed-interval norm must diverge there: in the original quantile x the derivative at the origin is \(dy/dx=XD/(YE)=1/\varepsilon\), and \((y-x)/[x(1/2-x)]\) tends to \(2(1/\varepsilon-1)\) as x↓0.

The real pressure identity \(vQ'=2\int_0^T XY\,dt-1\) supplies the analytic derivative on the sector; take its primitive and identify it at a positive real δ. Since \(XY=(1-x)(1-a)\), (3) gives \(\int XY=T-1+o(1)\). As \(\delta T=o(1)\) and \((1/d-1)W=o(1)\), this proves (1). The primitive has a common finite limit at δ=0 since its derivative is \(O(1+|\log |\delta||)\) on the sector. Integration along a radius contributes \(\delta(W+1)\) from W, and \(\delta(\log W+o(1))\) from log W. This gives the asserted expansion of Q itself.
