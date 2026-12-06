# Endpoint tangents at the White threshold for Erdős 241

This is a conditional result about the limiting spatial probability of a sequence attaining the scalar White upper bound. The coefficient-one upper bound in the Erdős problem remains open. The statements below are mathematical arguments, without a Lean verification receipt.

Write \(\widehat f(x)=\int e^{-2\pi ixt}f(t)\,dt\). Let \(\mu\) be the limiting probability on \([0,1]\), symmetric about \(1/2\). Put \(G=\widehat\mu\) and \(G_0(x)=e^{\pi i x}G(x)\), so \(G_0\) is real. Let \(h\) be the continuous density of \(\mu*\mu*\widetilde\mu\), where the tilde denotes reflection about zero. Let \(c\) be the scalar minimum, and put \(k=(c/6)^{1/4}\).

We use the following inputs from the earlier boundary-deficit argument. The function \(h\) equals \(c\) on \([0,1]\), satisfies \(h\le c\) everywhere, and is globally Hölder continuous of order \(1/2\). Every interval of length \(s\le1\) has \(\mu\)-mass at most \(C\sqrt s\). If \(\psi(t)=c-h(-t)\) for \(t\ge0\) and \(\psi(t)=0\) for \(t<0\), the missing marginal has mass \(d(s)=(\mu*\psi)(s)/c=s/2+O(s^2)\) as \(s\downarrow0\). Its first moment \(B(s)=c^{-1}\int t\psi(s-t)\,d\mu(t)\) satisfies \(s(1-d(s))=2d(s)-4B(s)\). These identities hold everywhere near zero by continuity if initially derived almost everywhere. Finally the quartic cusp gives vague convergence on \(\mathbb R\setminus\{0\}\),

\[
p^2|G_0(px)|^4\,dx\longrightarrow D(x)\,dx,
\qquad D(x)=\frac{c}{4\pi^2x^2}.
\]

[Source for these hypotheses](https://github.com/tharunekam/math-work/blob/08d979737443e414635bb24b2f581af083f26be0/research/math-fleet/workers/w34/runs/20261204-erdos241/RESEARCH_BOUNDARY_DEFICIT_SPECTRAL_CUSP.md)

## Statement

At every sequence of scales \(p\to\infty\), the measures \(\sigma_p(E)=\sqrt p\,\mu(E/p)\) converge vaguely on \([0,\infty)\), and the boundary deficits converge locally uniformly,

\[
d\sigma_p(t)\longrightarrow \frac{k}{\sqrt\pi}t^{-1/2}\,dt,
\qquad
\sqrt p\,\psi(t/p)\longrightarrow \frac{c}{k\sqrt\pi}\sqrt{t}
\quad(t\ge0).
\]

Consequently \(\mu([0,s])\sim 2k\sqrt{s/\pi}\), \(d(s)=s/2+o(s^2)\), and for every compact interval \(J\subset(0,\infty)\),

\[
\int_J\left|\sqrt p\,G_0(px)-
 \sqrt{2/\pi}\,k x^{-1/2}\cos(\pi px-\pi/4)\right|^4dx\longrightarrow0.
\]

## Tangent convolution and the two oscillatory moments

Take any sequence \(p\to\infty\). Passing to a subsequence gives vague convergence \(\sigma_p\to\sigma\) and locally uniform convergence \(\sqrt p\,\psi(t/p)\to v(t)\). The interval mass and Hölder bounds give compactness, \(\sigma([0,T])\ll\sqrt T\), and \(|v(t)|\ll\sqrt t\) on \(t\ge0\). Extend both limits by zero to the negative half-line. Scaling the mass identity gives

\[
(\sigma*v)(t)=ct/2\quad(t\ge0).
\]

Indeed the convolution before passing to the limit is \(pcd(t/p)\). On any bounded positive interval it only involves compactly supported translates of the continuous causal function \(v\).

Write \(Y_p(x)=\sqrt p\,G_0(px)\) and \(\theta_p(x)=\pi px\pmod {2\pi}\). On compact sets excluding zero, the quartic measures \(Y_p^4dx\) are bounded. After a diagonal extraction, the joint distributions of \((x,\theta_p,Y_p)\) under \(dx\) therefore have conditional probability limits \(\nu_x(d\theta,dy)\). More explicitly one takes vague limits against tests compactly supported in \(x\) and bounded continuous in \((\theta,y)\), using the fourth moment for tightness in \(y\), and disintegrates over \(dx\). The conditional \(\theta\)-marginal is normalized Lebesgue measure by integration of the nonconstant harmonics in \(x\). Moments in \(y\) through order three converge against bounded continuous phase tests, since their tails are uniformly integrable on compact sets. Truncation of \(y^4\) gives \(\mathbb E_x y^4\le D(x)\) almost everywhere.

Set \(A(x)=\mathbb E_x[y e^{-i\theta}]\) and \(B_3(x)=\mathbb E_x[y^3 e^{i\theta}]\). Then \(\widehat\sigma=A\) and \(\widehat v=-B_3\) away from zero in the sense of distributions. The first identity follows from \(\widehat{\sigma_p}=e^{-i\theta_p}Y_p\). For the second, use \(\sqrt p[c-h(-t/p)]\) on the whole real line. It has the same limit as the causal definition, is bounded by \(C\sqrt{|t|}\), and its transform away from zero is \(-e^{i\theta_p}Y_p^3\). The polynomial growth bounds justify convergence in tempered distributions.

The support of \(\mu\) eliminates all first-moment phase harmonics \(|j|\ge2\). Against a smooth compact frequency test \(f(x)\), the integral of \(fY_p e^{ij\theta_p}\) is an average against \(\sqrt p\,d\mu(t)\) of the rapidly decreasing transform of \(f\) evaluated at \(p[t-(1+j)/2]\). Its argument has absolute value at least \(p/2\) for \(t\in[0,1]\). Symmetrize \(\nu_x\) with its image under \((\theta,y)\mapsto(\theta+\pi,-y)\). This preserves \(A,B_3\) and the fourth moment, and it removes the zeroth harmonic of the first moment. Thus for the symmetrized law,

\[
g(\theta):=\mathbb E_x[y\mid\theta]=Ae^{i\theta}+\overline A e^{-i\theta}.
\]

## Boundary values and equality

On \(\Re z>0\) put \(m(z)=z^{1/2}\mathcal L\sigma(z)\) and \(n(z)=z^{3/2}\mathcal L v(z)\), using the principal powers. The tangent convolution gives \(mn=c/2\). Both functions are bounded analytic. Here are details to justify multiplying their boundary values.

For causal distributions let \(I^{1/2}\) denote convolution with \(t_+^{-1/2}/\sqrt\pi\). The transforms of \(T_m=(I^{1/2}\sigma)'\) and \(T_n=(I^{1/2}v)''\) are respectively \((2\pi ix)^{1/2}A(x)\) and \(-(2\pi ix)^{3/2}B_3(x)\) off zero. This follows by approaching the Fourier line through the Laplace half-plane, where the multipliers converge smoothly on compact intervals off zero. These expressions are globally bounded there by Hölder and \(D(x)\). Neither transform has a distribution additionally supported at zero. Indeed \(\int_0^T|I^{1/2}\sigma|(t)dt\ll T\) by Fubini and the mass bound, and \(|I^{1/2}v(t)|\ll t\). For any Schwartz \(f\), pairing either transform with \(f(x/\epsilon)\) and integrating its derivative or derivatives by parts costs \(O_f(\epsilon)\). In the first case sum the rapidly decaying derivative over dyadic intervals using the cumulative \(O(T)\) estimate. A bounded function satisfies the same bound. No nonzero combination of delta derivatives does so for all \(f\).

The Laplace transform of a causal distribution with bounded Fourier transform is bounded by that Fourier supremum. For an explicit argument translate it right by \(\eta>0\). For \(z=s+iy\) smooth \(e^{-s|t|}e^{-iyt}\) with a smooth compactly supported nonnegative approximate identity of width less than \(\eta/2\). Its Fourier transform has \(L^1\) norm at most one, by the Poisson kernel formula and modulation. Near the translated support it equals a constant times \(e^{-zt}\), with constant tending to one on shrinking the smoothing width. Pairing and then letting \(\eta\downarrow0\) gives the claimed bound. At the boundary coordinate \(z=s+2\pi ix\), the boundary values of \(m,n\) agree almost everywhere with the displayed bounded Fourier transforms, by uniqueness of distributional boundary limits for bounded analytic functions.

Their product now gives \(4\pi^2x^2 A B_3=c/2\), so \(2\operatorname{Re}(A B_3)=D(x)\). For almost every \(x\) the symmetrized conditional law satisfies

\[
D(x)\ \ge\ \mathbb E_x[y^4]\ \ge\ \mathbb E_x[g(\theta)y^3]
=2\operatorname{Re}(AB_3)=D(x).
\]

The second inequality is strict unless \(y=g(\theta)\) almost surely. Indeed its difference equals \(\mathbb E_x[(y-g)(y^3-g^3)]\) since \(\mathbb E_x[(y-g)g^3]=0\). The integrand is nonnegative and vanishes exactly at equality of its two real arguments. It follows that \(D(x)=\int g^4\,d\theta/(2\pi)=6|A(x)|^4\). The original unsymmetrized law is also supported on this graph, since it is a component of the symmetrized positive measure.

Thus the boundary modulus of \(m\) equals \(k\) almost everywhere. Because \(m\) and \(1/m=2n/c\) are bounded, \(\log|m|\) is bounded harmonic with constant boundary values, hence constant by the Poisson formula. So \(m\) is constant, and positivity on the positive real axis gives \(m=k\). Consequently \(n=c/(2k)\). Inverse Laplace transformation gives the asserted formulas for \(\sigma\) and \(v\). Every convergent subsequence yields these limits, proving convergence at all scales.

## The missing marginal and Fourier remainder

With \(p=1/s\), the rescaled missing marginal on \([0,1]\), divided by \(s\), tends to \(\pi^{-1}u^{-1/2}(1-u)^{1/2}\,du\). This follows by multiplying \(d\sigma_p(u)\) by \(\sqrt p\,\psi((1-u)/p)/c\), using local uniform convergence and the absence of endpoint atoms in the limit. The limiting mass is \(1/2\). After normalization to a probability the law is \(\mathrm{Beta}(1/2,3/2)\) and has mean \(1/4\). Therefore \(B(s)=s^2/8+o(s^2)\), and the exact first-moment identity gives \(d(s)=(s+4B(s))/(2+s)=s/2+o(s^2)\).

For \(x>0\), \(A(x)=k(2\pi ix)^{-1/2}\). Expand \((Y_p-2\operatorname{Re}(Ae^{i\theta_p}))^4\) on \(J\). The leading term converges by the quartic cusp, and the other terms converge by the phase moments of orders at most three. The limiting conditional graph makes the resulting integral zero. Approximation of the interval endpoints is permitted because the limiting quartic measure has a continuous density on \(J\). This proves the stated shell asymptotic.
