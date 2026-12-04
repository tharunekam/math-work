# A growing first-pole half-cap for balanced boards and review of the balanced Mellin profile

Let \(m=n>k\), let \(\tau=k/n\) range in a fixed compact interval of \((0,1)\), and put \(\beta=1-\tau\), \(\delta=1-u\), \(t=k\delta/(\beta-\delta)\), \(c_0(\tau)=\tau/\beta\). Use the exact normalization \(R_k=F/(H_0 z_0^k)\) and all physical prices of BALANCED_FIRST_POLE_MELLIN_LIMIT.md (Git blob 894e160c1799f57f7233c2f9b9caa9e52012c64d). There is a constant \(\eta>0\), depending only on the aspect interval, such that, uniformly as \(k\to\infty\),
\[
 \frac{(\log k)^t R_k(t)}{D_k(t)c_0(\tau)^{-t}}=1+o(1),\qquad
 D_k(t)=\frac{\Gamma(k+t)}{\Gamma(k)k^t},
 \quad |t|\le\eta\log\log k,\quad \Re t\ge-1/4. \tag{A}
\]
Consequently, for some fixed \(c>0\) and all sufficiently large \(k\), the natural numerator is nonzero in the growing half-cap
\[
 \Re(1-u)\ge0,\qquad k|1-u|\le c\log\log k . \tag{B}
\]
The transform itself is zero-free in its intersection with the open physical disk. The constants are uniform on the fixed aspect interval. The saturated square has \(\beta=0\) and lies outside this theorem.

## Review of the fixed-parameter profile

Multiplying the original reverse rates by \(\tau\) gives \(\tau\lambda_{k-e}=k\delta+(\beta-\delta)e\), \(\tau w=\beta-\delta\), and \(\tau e/m=\tau^2e/k\). Dividing by \(\beta-\delta\) gives U rate \(t+e\), V rate one, mark \(q=\beta k/(k+\tau t)\), and continuous loss \(\alpha ed/k\) with \(\alpha=\tau^2(k+t)/(\beta k)\). In particular the varying physical price is retained.

For positive real \(t\), beta-gamma independence of successive ratios and exponential Dirichlet spacings gives the conditional bridge with endpoint \(Y_k=1\) and \(k-1\) independent uniforms on \([x,1]\). The joint event-count success probabilities are \(x\log(1/x)/(1-x)\) for an ordinary label and \(x\) at the endpoint, independently across labels. Conditional on U, \(d(y)\) is binomial with \(k-e(y)\) trials and success probability \(e^{-y}\). These facts give the stated mean absolute errors for the empirical loss \(J_k\), including the distinguished-label correction. The small-\(s\) bound \(C s(1+|\log s|)\) in that manuscript in fact regularizes on all \(\Re t>-1\) locally for large \(k\); its simpler \(Cs^{1/2}\) suffices on the advertised strip. The tail is integrable with all fixed polynomial powers. The reciprocal gamma factor is entire at \(t=0\), where it vanishes, and the regularized identity agrees with the physical rational germ on \(t>0\). These checks establish the fixed-compact profile and stated fixed half-cap in the cited manuscript.

## An absolute approximation before taking Mellin transforms

Write \(L=\log k,\ H=\log L,\ x=s/(kL),\ T=\log(1/x)\). Set \(G_k=(1-x)^{k-1}\mathbb E_x[q^N e^{-\alpha J_k}]\) on \(0<s<kL\), and zero thereafter. For \(|t|\le H\), all large \(k\) satisfy \(|q|\le1-c_1,\ \Re\alpha\ge c_1>0\), and
\[
 |q-\beta|+|\alpha-\tau^2/\beta|\le C H/k.
\]
Constants below may depend on the fixed aspect interval. Fix any constant \(A\ge1\), independent of \(k\). For \(0<s\le AH\), the loss estimates from the conditional bridge imply
\[
 \mathbb E_x|J_k-s|
 \le C_A\left[\sqrt{s/L}+\frac{s(1+H+|\log s|)}{L}
                     +\frac{s^2}{kL}\right]. \tag{C}
\]
Indeed the fluctuation costs \(C\sqrt{kx}+C xT/(1-x)\). The deterministic integral is \(kx[T+O(1)]/(1-x)\), with uniform \(O(1)\), since \(\int_0^T p(y)dy\le(1-x)^{-1}\) and \(\int_0^T e^{-y}dy\le1\). Now \(T=L+H-\log s\), giving (C).

Put \(p=xT/(1-x)\). The exact binomial endpoint expression is \(\mathbb E_x q^N=(1-(1-q)x)(1-(1-q)p)^{k-1}\). On this same range \(kp=O_A(H+1)\). Since \(|1-(1-q)p|\le1\) and \(|e^{-(1-q)p}|\le1\), a one-factor Taylor bound followed by telescoping bounds the cost of replacing the second factor by \(e^{-(k-1)(1-q)p}\) by \(Ckp^2\). Comparing its exponent with \(-\tau s\) costs at most \(C[|kp-s|+p+sH/k]\), by the Lipschitz bound for the exponential on the left half-plane. Also \(|kp-s|\le C_A[s(H+|\log s|)/L+s^2/(kL)]\). The endpoint factor costs \(Cx\). Replacing \(J_k\) by \(s\) costs at most \(|\alpha|\mathbb E|J_k-s|\), even with the correlated mark, by \(|q|\le1\). Finally \(|(1-x)^{k-1}-1|\le kx\) and \(\tau+\tau^2/\beta=c_0(\tau)\). These bounds yield
\[
 \begin{aligned}
 |G_k-e^{-c_0s}|&\le C_A(1+H)^3L^{-1/2}\sqrt{s} &&(0<s\le1),\\
 |G_k-e^{-c_0s}|&\le C_A(1+H)^3L^{-1/2} &&(1\le s\le AH). \tag{D}
 \end{aligned}
\]
For the first bound, \(s|\log s|^j\le C_j\sqrt{s}\) on \((0,1]\) for every fixed \(j\). For \(AH\le s\le\sqrt{k}\), the absolute endpoint mark gives \(|G_k|\le e^{-c_2s}\) since \(T\ge L/2\). For \(\sqrt{k}\le s<kL\), the beta cutoff alone yields \(|G_k|\le e^{-s/(2L)}\). The reference \(e^{-c_0s}\) obeys both tail bounds after decreasing constants.

## Bounds that retain the oscillatory gamma normalization

Write \(\sigma=\Re t,\ b=\max(\sigma,0)\). For \(\sigma\ge-1/4\),
\[
 \frac1{|\Gamma(t)|}\le \frac{C(1+|t|)e^{C|\Im t|}}{\Gamma(1+b)}. \tag{E}
\]
For example, use \(\Gamma(1+\sigma)/|\Gamma(1+t)|
=\prod_{j\ge0}(1+(\Im t)^2/(1+\sigma+j)^2)^{1/2}\).
The logarithm is at most \(C(1+|\Im t|)\) by the decreasing integral bound, uniformly for \(1+\sigma\ge3/4\), and \(\Gamma(1+t)=t\Gamma(t)\). The interval \(-1/4\le\sigma\le0\) costs a bounded factor.

The regularized physical identity from the cited manuscript, with \(e^{-c_0s}\) subtracted, is
\[
 \frac{L^tR_k}{D_k(t)}-c_0^{-t}
  =\frac1{\Gamma(t)}\int_0^\infty s^{t-1}(G_k(s,t)-e^{-c_0s})\,ds. \tag{F}
\]
This continuation holds throughout the indicated growing bounded region for each sufficiently large \(k\), since the bridge integral after subtraction is locally holomorphic, the original beta integral agrees on \(t>0\), and the compact-domain bounds cover the paths of continuation. On \((0,1)\), (D) has an integrable factor \(s^{\sigma-1/2}\). On \([1,AH]\) use \(\log(AH)(AH)^b\). For \(0\le b\le\eta H\), Stirling's real bound gives
\[
 \frac{(AH)^b}{\Gamma(1+b)}\le C(1+AH)\,
         \exp[\eta H(1+\log(A/\eta))]\qquad(0<\eta<1).
\]
The bounded \(b\) case is included, while for \(b\ge1\) the exponent \(b(1+\log(AH/b))\) is increasing up to \(AH\). Choose \(A\) large enough that \(c_2 A/2>2\), then choose \(\eta\) so small that \(C\eta+\eta(1+\log(A/\eta))<1/8\) in these estimates. Consequently (D) and (E) bound the total from \(s\le AH\) by \(O(L^{-1/3})\) for all sufficiently large \(k\); polynomial factors in \(H\) have been absorbed.

For \(AH\le s\le\sqrt k\), the tail contribution after (E) is bounded by \(C(1+|t|)e^{C|t|}e^{-c_2 AH/2}\), since \(\int_1^\infty s^{\sigma-1}e^{-c_2s/2}ds\le C^{1+b}\Gamma(1+b)\). For \(s\ge\sqrt k\), the corresponding estimate is \(C(1+|t|)e^{C|t|}e^{-\sqrt k/(4L)}(4L)^{b+1}\). Both are \(o(L^{-1/3})\) under the choices above, reducing \(\eta\) if needed. Since \(|c_0^{-t}|\ge\exp[-\eta H\sup_\tau|\log c_0(\tau)|]\), a final reduction of \(\eta\) gives (A). The factor \(D_k\) has no zero or pole on this region.

In (B), \(|t|\le CcH\) and \(\Re t\ge-C c^2 H^2/k\) by rationalizing \(\delta/(\beta-\delta)\). Choose \(c\) sufficiently small. All remaining physical pivots with \(d\ge1\), up to the stipulated nonzero scalar, are \(t+e+d(1+\alpha e/k)\); their real parts exceed \(3/4\). The zero-count pivots are exactly canceled by \(H_0\). This proves the natural numerator statement and its physical-disk corollary. This is an ordinary analytic result for the specified half-cap.
