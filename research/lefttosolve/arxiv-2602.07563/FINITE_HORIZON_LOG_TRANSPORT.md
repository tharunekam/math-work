# A finite-horizon transport bound retaining the dissipation

Use the survivor polynomial notation and proven log-transport equation (1)–(5) of [the saturated proof](FIXED_SATURATED_ORIGIN_DISKS.md). The following implication uses the general early marked prefix lemma described below. It requires that lemma for nonsaturated prefixes; the saturated edge-word seed alone is insufficient there.

**General early marked prefix input.** At horizon count \(m\) with arbitrary matching prices \(w_i=mn/[k(n-k+i)]\) (in particular \(i w_i\le m\)), let \(E_j(y)\) be the actual tilted mass with terminal factor \((1+y)^q\) for \(q\) survivors. For \(0\le j\le\min(k,\lfloor m/48\rfloor)\), \(|u|\le1/512\), \(|y|\le1/3\), this polynomial is nonzero.

Given that input, every board with an exactly saturated dimension satisfies the fixed disk \(|u|\le1/512\). In a board \(m,n>k\), choose the larger dimension as \(m\) and put \(g=m-k\). The finite-horizon physical matching MGF is nonzero throughout
\[
                |u|\le \frac{1}{100000[1+\log(m/g)]^2}.
\]
In particular all finite horizons include a disk of radius \(1/[100000(1+\log(k+1))^2]\), and every fixed positive longer-side surplus fraction gives a radius independent of rank. The argument below retains information lost by discarding the dissipative second derivative in the simple propagation estimate.

## Physical equation and the saturated endpoint

Write \(z=(mn/k)u\), \(h_j=n-k+j\), \(\nu_j=m-j\), and \(\tau_j=z/h_j\). For each finite stage the exact survivor equation is
\[
 E_j+\big((1-\tau_j)y-\tau_j\big) E'_j/\nu_j=(1+y)E_{j-1}.
\]
The physical final transform is \(E_k(0)\) when \(m>k\). When \(m=k\), the last horizon is infinite and the transform is \((1+p_k)E_{k-1}(p_k)\), with \(p_j=\tau_j/(1-\tau_j)\). The two elementary bounds
\[
 |\tau_j|\le \frac mj |u|,\qquad
 |\tau_j-\tau_{j-1}|\le\frac{m|u|}{j(j-1)}\quad(j\ge2)                         \tag{1}
\]
follow from \(nj\le k(n-k+j)\) and \(n-k+j-1\ge j-1\). For \(m=k\), the late-stage square proof applies verbatim: the thresholds, mark radii and root distances use only (1). The general prefix input supplies \(E_{\lfloor k/48\rfloor}\ne0\) on the required seed disk. This proves the saturated assertion, also after transposition.

## Positive finite horizon

Let \(g=m-k\ge1\), \(H=1+\log(m/g)\), \(a=1/(100H)\), \(c=1/100000\), \(0<|u|\le c/H^2\). The real case \(u=0\) is immediate. Set \(J=\lfloor m/48\rfloor\). If \(k\le J\) apply the prefix input at \(y=0\). Otherwise all \(j>J\) satisfy \(|\tau_j|\le48c/H^2\), and all these stages have \(\nu_j\ge1\). Take
\[
           R_j=\frac{2m|u|}{j}\le\frac{96c}{H^2},\qquad
           \gamma_j=(1-\tau_j)/\nu_j .
\]
For \(j\ge J+2\), (1) gives \(|p_j-p_{j-1}|\le R_{j-1}-R_j\), because \((1-48c)^{-2}<2\). At the first such stage \(j=J+1\), roots of \(E_J\) lie outside \(|y|\le1/3\), so its old normalized log, recentered at \(p_j\), has norm \(B_{\rm old}(r)\le4Jr\) for \(r\le R_j\). Indeed \(1/3-|p_j|-R_j>1/4\), and its degree is at most \(J\). This also covers \(J=0\).

Define scalar majorants \(M_J=4J/(m-J)\le4/47\) and, for \(J<j\le k\),
\[
          M_j=\frac{(\nu_j+1)M_{j-1}+2}{\nu_j+1-a}.
\]
These are \(<3H\) uniformly. In fact \((\nu+1)/(\nu+1-a)\le\exp(a/\nu)\), \(2/(\nu+1-a)\le2/\nu\), and \(\sum_{j=J+1}^k\nu_j^{-1}\le1/g+\log(m/g)\le H\). Iterating gives \(M_j\le e^{1/100}(4/47+2H)<3H\).

We prove that the actual polynomial is nonzero on the closed disk of radius \(R_j\) around \(p_j\), with normalized logarithm \(L_j(w)=\log(E_j(p_j+w)/E_j(p_j))\) satisfying
\[
                  B(L_j;r)\le \nu_j M_j r\qquad (0\le r\le R_j).
\]
By the center shift and the previous stage, the old log has norm \(\le(\nu_j+1)M_{j-1}r\), including the separate first-stage bound just established. The constant \(E_j(p_j)\) is nonzero by the centered equation. Temporarily impose \(B(L_j;r)\le8H\nu_j R_j\). Then the nonlinear variable \(X=\gamma_j D L_j\) obeys
\[
 \|X\|_r\le (1+48c)\,8H R_j\le \frac{768c(1+48c)}{H}<\frac{0.0077}{H}.
\]
Since \(\nu_j\Re\gamma_j\ge1-48c/H^2\), \(\nu_j|\gamma_j|\le1+48c/H^2\), this gives the **retained** absorption margin
\[
 \Re\gamma_j-|\gamma_j|\frac{\|X\|_r}{1-\|X\|_r}
                      \ \ge\ \frac{1-a}{\nu_j}.
\]
For example \(48c+ (1+48c)0.0077/(1-0.0077)<0.01\) suffices after extracting \(1/H\). The explicit source \(|1-\tau_j|r/(1-|1-\tau_j|r)\) is at most \(2r\). In the coefficient estimate for the log-transport equation, retain this margin times \(\|D^2 L_j\|_r\ge B(L_j;r)\). This yields
\[
 \left(1+\frac{1-a}{\nu_j}\right) B(L_j;r)
                       \le (\nu_j+1)M_{j-1}r+2r .
\]
It proves the asserted bound, improving the temporary barrier from \(8H\nu_jR_j\) to at most \(3H\nu_jR_j\). Continue in radius as in the saturated proof: the coefficient norm cannot remain bounded at the first polynomial zero, and no first crossing of the temporary barrier can occur. This establishes the closed-disk bound throughout the finite stages. Finally \(|p_k|\le(m/k)|u|/(1-48c)<R_k\), so the physical evaluation \(E_k(0)\) is nonzero.

The cutoff condition uses \(g\ge1\), so \(m/g=1+k/g\le k+1\). A positive relative gap bounds \(H\) independently of rank. For \(g\) fixed, the displayed proof permits an inverse-square logarithmic loss; removing that loss or extending the disk to radius one requires further control.
