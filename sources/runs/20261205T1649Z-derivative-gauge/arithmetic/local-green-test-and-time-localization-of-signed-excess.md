# A localized Green test for the original signed multiplier

Fix a point \(0<x<1\) of finite positive derivative \(d\) of the totient-ratio distribution. Put \(C=xe^\gamma d\), \(a=7/10\), \(\rho=21/10\), \(z=\log T_n\), \(h=\log n/z\). All row measures, eligibility, \(V_0,D,J\) and endpoint conventions are those in the W28 arithmetic notes “Pointwise signed zeroth moment on every terminal shelf” and “Bounded-error full raw signed comparison”. The measure \(D\) marks actual ordered short last-prime successors. \(J\) uses the original clipped real short interval with no terminal upper cutoff. An index on either measure evaluates the indicated nonnegative weight at the terminal.

**Local Green identity.** Take nonzero \(0\le\psi\in C^1_c((1,2))\), \(A=\int\psi(v)\,dv/v\). With \(c(u)=1+(\rho-1){\bf1}_{u<a}\) let
\[
 {\cal K}G(h,\tau)=\int_{1/(1+h)}^1 c(u)G(u(1+h),\tau/u)\,du,\qquad
 G=\sum_{k\ge0}{\cal K}^k[\psi(\tau)].
\]
Use terminal weight \(G(h_m,\log T_m/L)\) at parent horizon \(e^{2L}\). Then on every sufficiently large scale, with a convergent error,
\[
 D_G-\rho J_G=\sum_n V_0(n)\psi(\log T_n/L)+o(1)\longrightarrow CA. \tag{1}
\]

Here are the uniform estimates required to use the full signed comparison. The height-only Green potential \(f=\sum K_\rho^k1\) satisfies \(f(h)\asymp(1+h)^\alpha\), where \(\alpha=(\rho-1)a^{1+\alpha}\), by “Critical Green weight for the original signed multiplier”. Thus \(0\le G\le\|\psi\|_\infty f\), \(G=0\) for \(\tau\ge2\), and \(|\partial_{\log\tau}G|\le\|\partial_{\log\tau}\psi\|_\infty f\), by termwise differentiation using local uniform domination. Writing \(b=1+h\), the two terms in \({\cal K}G\) are \(b^{-1}\int_1^{db}G(y,\tau b/y)dy\) for \(d=1,a\), with coefficients \(1,\rho-1\). Differentiate the upper boundary, the prefactor and the second argument of the integrand. Their sum in absolute value is \(O(b^{\alpha-1})\), uniformly in \(\tau\). Extend below \(h=1\) by freezing height at 1 when handling geometric boundary errors. For each fixed \(h\), \(G(h,\tau)\to0\) as \(\tau\downarrow0\). In fact with \(\beta=10^{-4}\),
\[
 G(h,\tau)\ll \tau^\beta(h+1/4).
\]
Indeed \(K_\rho U\le .995U\) for \(U=h+1/4\). Inserting \(u^{-\beta}\) costs at most \(4.2\beta U/(1-\beta)\), since \(U(u(1+h))/U(h)\le2\). Sum the resulting strictly contracting geometric majorant and use \(\psi(\tau)\ll\tau^\beta\).

Apply the proof of the bounded-error arithmetic replacement in the critical Green note. On the long shrinking mesh, the extra logarithm-of-time argument varies by \(O(z^{-3})\) per cell, since \(\Delta w\le w/z^2\) and \(d\log t/d\log w=O(1)\). In evaluating the real density the time argument is exactly \(\tau/u\), so only the same height and endpoint errors arise. All majorants in that proof are absolutely summable and independent of \(L\). For each fixed parent the finitely many actual long successors and the finite real row tend to zero after testing. In the model \(u\ge1/(1+h)>0\) for fixed \(n\); the exact real row has a positive lower cutoff. The exceptional-parent real mass and the exceptional-parent true long children are absolutely summable with envelope \(1+h^\alpha\). Fixed small seeds and the ordering correction also tend to zero by the same domination. Thus the total arithmetic error is \(o(1)\). The positive long spill is identically zero since its terminal would have \(\log t/L>2\). The identity \(G-{\cal K}G=\psi\) gives (1); the calibrated sharp-defect law \(\sum_{z\le v} z^2 V_0(n)\sim Cv^2/2\) yields its limit by partial summation.

**Negative upper away from early terminal times.** Suppose the full raw bounded-height escape alternative holds:
\[
 \sum_{v<z\le2v,\,h\le H}V_0(n)\to0\quad(v\to\infty)
\]
for each fixed \(H\). Put \(T\phi(\tau)=\int_0^1c(u)\phi(\tau/u)du\), \(\Phi=\sum_{k\ge0}T^k\psi\). For each fixed \(0<\epsilon<1\),
\[
 \lim_{L\to\infty}(D_G-\rho J_G)|_{\epsilon\le\log t/L\le2}
   =-(\rho-1)aC\int_\epsilon^2\Phi(\tau)\,d\tau/\tau. \tag{2}
\]
On \(\tau\ge\epsilon\), the possible total logarithmic time jump for a contributing path is at most \(\log(2/\epsilon)\). Integration over its ordered jump simplex bounds the \(k\)-th term by \(\|\psi\|_\infty(\rho\log(2/\epsilon))^k/k!\). Therefore \(\Phi\) is bounded and continuous there. Also \(0\le G\le\Phi\), with **exact equality** when \(h\tau\ge2\). Indeed each update preserves \(h_i\tau_i=(1+h_{i-1})\tau_{i-1}\ge h\tau\). Before hitting the support all \(\tau_i\le2\), so every state has height at least 1 and no path is killed.

The true unweighted short terminal measure on this compact converges weakly to \(aC\,d\tau/\tau\). The total terminal law is \(C\,d\tau/\tau\) by the sharp-defect law. The ordered long model tends to \((1-a)C\,d\tau/\tau\) by the summable long replacement and the change of variable \(\tau_{\rm parent}=u\tau\), \(a\le u\le1\); the geometric cutoff is automatic on these states. Equivalently apply the shelf proof at any pair of fixed positive endpoints. For the real short model, start with all \(0<u<a\); its limit is \(aC\,d\tau/\tau\). To justify the zero endpoint first discard parent time \(z/L<\xi\); for \(\epsilon\le\tau\le2\) its cost is \(O_\epsilon(\sum_{z<\xi L}zV_0/L)=O_\epsilon(\xi)\). The clipped-out part with \(u\le\delta\) has limiting mass at most \(C\delta\log(2/\epsilon)\) by the same unrestricted computation. With \(u>\delta\), every clipped-out term has bounded parent height, and lies in \(\delta\epsilon\le z/L\le2\), so escape removes it. This proves the claimed marginal for \(J_0\). Both terminal measures also escape every bounded height on that compact: \(D_0\) is dominated by the total actual measure; for \(J_0\) split \(u\le\delta\) as above, then \(u>\delta\) and bounded terminal height force bounded parent height. The exact endpoint errors, including enlarged parents, vanish by dominated convergence as in (1). Now \(G=\Phi\) except on a bounded-height set on this compact. Its two endpoint times have zero limiting mass. This proves (2) without a prime asymptotic at subunit or intermediate short offsets.

Subtract (2) from (1). The early-time signed mass on \(\log t<\epsilon L\) converges to
\[
 C\left(A+(\rho-1)a\int_\epsilon^2\Phi(\tau)\,d\tau/\tau\right).
\]
The exact order as \(\epsilon\downarrow0\) is obtained from the nonlattice key renewal theorem. Writing \(y=-\log\tau\), the tilted jump density is \(p(s)=c(e^{-s})e^{-(1+\alpha)s}\) on \(s\ge0\). It has integral 1 by the exponent equation and finite positive mean \(\mu_\alpha\). The tilted forcing \(e^{-\alpha y}\psi(e^{-y})\) is continuous and compactly supported (translate the lower endpoint to zero). Hence
\[
 \tau^\alpha\Phi(\tau)\to \mu_\alpha^{-1}\int v^\alpha\psi(v)\,dv/v.
\]
The early signed mass consequently grows in the iterated limit as \(C(\rho-1)a\epsilon^{-\alpha}(\alpha\mu_\alpha)^{-1}\int v^\alpha\psi(v)\,dv/v\). Reference for the nonlattice key renewal theorem: W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, ch. XI. In (2) the cutoff is fixed while the scale tends to infinity.

**A positive scalar model for the moving-cutoff obstruction.** Work on log-time \(y\in\mathbb R\). A transition sends \((h,y)\) to \((u(1+h),y-\log u)\). Write \(K_l,K_s\) for the unmultiplied long \(a\le u\le1\) and short \(1/(1+h)\le u<a\) kernels. Give the short terminal source \(\eta=aC\,dy\,\delta_{H(y)}\), where \(H\ge1\) is bounded on left half-lines and tends arbitrarily slowly to infinity on the right. Set
\[
 \mu=\sum_{k\ge0}(K_l^*)^k\eta,\quad D=\eta,\quad J=K_s^*\mu .
\]
All are positive. Since \(a(1+h)>1\), a long step has time kernel independent of height and total mass \(1-a\); thus the time marginal of \(\mu\) is exactly \(C\,dy\), by translation invariance. For each fixed generation the initial time differs from terminal time by \(O(k|\log a|)\) and the terminal height is at least \(a^k H(y_{\rm initial})\), so raw bounded-height escape follows after bounding the generation tail by \(C(1-a)^k\). Real-short escape and its local raw marginal follow by the preceding split at \(u=\delta\). For any fixed scale with \(G_L(h,y)=G(h,e^y/L)\), these integrals are finite. Indeed \(G_L=0\) above \(y=\log(2L)\), and below this bound the source height is bounded, while long descendant height grows by at most \(k\); near the left tail use \(G_L\ll(e^y/L)^\beta(1+h)\). The exact identity
\[
 (D-\rho J)(G_L)=\mu[(I-K_l-\rho K_s)G_L]=CA
\]
holds at every scale. The negative macroscopic limit and compensating early residual (2) follow in this positive model from the very same marginal calculations.

In particular integrating over any finite log-scale plateau against any nonnegative bounded compactly supported weight preserves these identities by Fubini. Taking longer plateaux by itself supplies no new signed upper. Under a terminal multiplier \(\tau^\sigma\) the limiting macroscopic absolute integrand near zero is proportional to \(\tau^{\sigma-\alpha}d\tau/\tau\): it diverges for \(\sigma\le\alpha\) and for \(\sigma>\alpha\) the altered test does not satisfy (1). In fact the transfer kernel acquires the factor \(u^{-\sigma}\) upon multiplying a test by terminal \(\tau^\sigma\), as follows by direct substitution. These observations exclude an inference based only on scalar calibration, positive rows and clipped renewal with a moving lower cutoff. The construction assigns a positive terminal source arbitrarily; realizing those source weights by the individual totient arithmetic remains the missing input.

For \(\sigma>\alpha\) the Mellin-regularized signed terminal integral in fact converges in the arithmetic escape alternative to
\[
 -(\rho-1)a C\,\frac{\int_1^2 \tau^\sigma\psi(\tau)\,d\tau/\tau}
 {1-\int_0^1c(u)u^\sigma du}.
\]
Indeed \(G\le\Phi\ll\tau^{-\alpha}\) at every height for \(\tau\le2\), by the renewal limit. The total actual raw terminal mass in every doubling interval of log-time is \(O_x(1)\) by the ordinary dyad bound. The total real terminal mass satisfies the same doubling bound: on a shell \(v<z_{\rm child}\le2v\), the unrestricted row costs \(O(\min(1,z/v))\) per parent with \(z\le2v\), and \(\sum_{z\le2v}zV_0\ll_x v\); the summable errors in passage to the exact rows are harmless for a bounded shell indicator. This gives an \(O_x(\epsilon^{\sigma-\alpha}/(1-2^{-(\sigma-\alpha)}))\) early error in the Mellin test, independently of \(L\) for fixed \(\sigma>\alpha\). The main term follows from (2) and Tonelli applied to the free series. In the original arithmetic comparison its drift has the extra term
\[
 (I-{\cal K})(\tau^\sigma G)=\tau^\sigma\psi(\tau)-
 \tau^\sigma\int c(u)(u^{-\sigma}-1)G(u(1+h),\tau/u)\,du
\]
with the original lower bound on the integral. Thus the negative regularized limit has a specific negative correction to the positive source. The error bound degenerates as \(\sigma\downarrow\alpha\). The scalar model allows the reference measures for spatial averaging to be prescribed separately off the one centre. Its negative conclusion concerns inference from scale integration alone, without an arithmetic relation coupling neighbouring centres.
