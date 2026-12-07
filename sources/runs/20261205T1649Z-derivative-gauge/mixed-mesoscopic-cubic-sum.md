# The critical cubic sum of a conditional prime-exponent cloud

Use the Euler law, positive finite derivative hypothesis and notation of [polynomial-mesoscopic-occupancy.md](polynomial-mesoscopic-occupancy.md). Let \(\Xi\) be any vague subsequential limit on \((0,1]\) of the prime-exponent point measure conditioned on \(Y\in y+I/H\). There are absolute constants \(C_0,C,c>0\) such that
\[
 \Pr\left\{\sum_{\substack{u\in\Xi\\0<u\le v}} u^3>M\right\}
 \le C\exp(-cM/v^3)\qquad (0<v\le1/2,\ M\ge C_0).                         \tag{1}
\]
In particular \(\sum_{0<u\le1}u^3\) is finite almost surely and integrable. In each fixed limiting process the cubic weight below \(v\) tends to zero in mean as \(v\downarrow0\). The estimate concerns actual vague limits at fixed positive exponents. It does not preclude excess weight at exponents tending to zero with \(H\), and it does not establish finiteness of the first-power sum.

## A mixed-band Fourier certificate

Fix \(r=1.02\) and a finite grid of bands \([b_j,rb_j)\) with \(b_{j+1}=rb_j\). Its least band starts at \(a>0\), and its highest endpoint is below 1. Fix a vector of integers \(n_j\ge0\) with \(n_0>0\). Suppose, for an absolute sufficiently large \(B\), that
\[
 \sum_{j:\, rb_j\le t/1.12} n_j b_j^3 \ \ge B t^3
                  \qquad (1.2a\le t\le4).                                  \tag{2}
\]
Then the limiting probability of the count vector \((n_j)\) in those bands equals its ordinary independent Poisson probability. A continuity grid for the chosen limit is sufficient. The assertion is about the specified bands and makes no requirement on the smaller exponents.

Expand mixed factorial moments with \(k_j\ge n_j\) labels in each band, initially allowing repeated indices and ignoring the zero-bit conditions after Palm deletion. Use smooth dyads \(Q_i\) and let \(Q=\min_i Q_i\). For the normalized Fourier variable \(\xi\) of the tuple \(Q\sum_i d_i\log(p_i/(p_i-1))\) put \(t=\log_H(Q|\xi|)\). The \(d_i\) are fixed positive integer coefficients. At \(Q^{1/4}\le|\xi|\le H^3\) and large \(H\), we have \(1.2a<t<4\), allowing constant-factor dyad extensions. If \(rb_j\le t/1.12\), each variable from that band has normalized prime-odds characteristic function
\[
                   \ll H^{-c_1 b_j^3/t^2} .
\]
Indeed its prime-frequency parameter is \(d_i Q|\xi|/(2\pi Q_i)\), inside \([Q_i^{1/20},Q_i^{2t/b_j}]\) with room for fixed factors and large \(H\). The polynomial saving of polynomial-mesoscopic-occupancy.md gives the claim. To make constants uniform in the continuous \(t\) for this fixed grid, partition \(1.2a\le t\le4\) into finitely many intervals of endpoint ratio at most \(1.01\), use a fixed upper exponent for each interval, and decrease the absolute \(c_1\). The variables outside this sum have normalized transforms bounded by 1.

By (2) the product on this frequency range is \(O((Q|\xi|)^{-c_1 B})\), with constants depending on the fixed grid, vector and coefficients. Choose \(B\) with \(c_1 B>10\). The high-frequency inversion integral is \(o(1)\). Above \(H^3\) the smooth fine test has rapid Fourier decay since its normalized width is \(Q/H\ge H^{-1}\). On the coarsest dyad the short-interval PNT at resolution \(Q^{-1/4}\) in normalized coordinates gives a bounded Lipschitz density of integral one, as in high-factorial-all-cutoff-tangents.md. Convolving it with the other variables, using the high-frequency estimate, and integrating against the rescaled residual Euler law at its derivative centre gives \(L|I|/H+o(H^{-1})\) times the product of the dyadic odds. All shifts have size \(O(1/Q)\) for this fixed vector. Smooth dyadic upper and lower approximations and summation are the same as in that note.

For the repeated-index and zero-bit corrections it suffices to give an upper estimate after merging coinciding labels. Let \(q\) be the sum of the lower band endpoints for the excess copies, counting multiplicity. Any additional odds cost \(O(H^{-q})\). Merging removes at most \(qt^2\) from the sum in (2) at frequency exponent \(t\), since \(b_j^3\le t^2 b_j\) in each contributing band. A doubled jump coefficient from a reselected bit costs an additional odds and need not remove any variable. The smallest occupied band and smallest dyad are preserved when identical sites are merged. For \(t\ge2q/B\) the product still decays as \((Q|\xi|)^{-c_1 B/2}\). The uncovered part of \(Q^{1/4}\le|\xi|\le H^3\) has length at most \(2H^{2q/B}/Q\) and the product there is bounded by 1. The smoothed normalized density thus has upper bound \(O(1+H^{2q/B}/Q)\). Its support lies in a fixed compact set in the \(Q\)-rescaling, where the residual Euler law has mass \(O(1/Q)\) by differentiability. The integrated contribution before the excess odds is \(O(H^{-1}(1+H^{2q/B}))\). If there is a repeat, \(q\ge a>0\); multiplication by \(H^{-q}\) gives \(o(H^{-1})\). The same upper estimate applies to enlarged smooth indicator majorants. This verifies the Palm corrections even for collisions below an intermediate frequency threshold.

All mixed factorial moments for \(k_j\ge n_j\) therefore have the ordinary limits. Size-bias by \(\prod_j(N_j)_{n_j}\). The biased probabilities converge to the corresponding independent shifted Poisson laws by their factorial moments and moment determinacy. Removing the bias on the event \(N_j=n_j\) yields the claimed equality. For any fixed grid with lowest occupied certificate band one may sum these equalities over the countable set of vectors satisfying (2) in the limiting process.

## Extracting a certificate

Fix a terminal grid endpoint \(w\le0.52\), and suppose the cubic weight in a finite string of bands below \(w\) exceeds \(M\). Move every point in a band down to its left endpoint \(b_j\), preserving its multiplicity \(N_j\); this retains at least \(r^{-3}M\) cubic weight. Set \(A=30 B\). If \(r^{-3}M>A4^3\), the function
\[
        D(s)=A s^3-\sum_{b_j<s}N_j b_j^3
\]
on the interval from the first included grid endpoint to 4 attains its maximum at an occupied grid point \(a\). Indeed it is positive at the first endpoint, negative at 4, is strictly increasing between occupied grid points, and takes the value before the downward jump at each such point. For every \(a<s\le4\),
\[
             \sum_{a\le b_j<s}N_j b_j^3\ge A(s^3-a^3).
\]
For \(1.2a\le t\le4\), put \(s=t/(1.12r)\). Then \(s>a\) and \(30(s^3-a^3)>t^3\); the worst case is \(t=1.2a\), where \(30((1.12r)^{-3}-(1.2)^{-3})>1\). All \(b_j<s\) satisfy \(rb_j\le t/1.12\). Thus the actual count vector from \(a\) to \(w\) satisfies (2). This argument applies to an infinite cloud with cubic mass greater than \(M\) by first keeping a sufficiently large finite truncation.

## Summing over possible starting bands

For any specified \(a=w r^{-(n+1)}\), the probability of a certificate for \(\Xi\) equals the corresponding probability for the ordinary Poisson process \(\Pi\) on the finite string of \(n+1\) bands ending at \(w\). We use two upper bounds for this probability.

First (2) at \(t=4\) implies
\(Z_w=\sum_{u\in\Pi,\, u\le w}u^3\ge64B\).
The ordinary Poisson Laplace functional gives
\(\mathbb E\exp(Z_w/w^3)=\exp(\int_0^1(e^{z^3}-1)\,dz/z)<\infty\).
This bounds the certificate probability by \(C\exp(-64B/w^3)\).

Second apply (2) at successive grid points \(t=r^i a\) between \(1.2a\) and \(w\), divide by \(t^3\) and sum. Every point counted in band \(j\) contributes at most \(\sum_{i\ge j}r^{-3(i-j)}=(1-r^{-3})^{-1}\). Hence the ordinary total count in the \(n+1\) bands is at least \(B(1-r^{-3})(n-O_r(1))\). Its law is Poisson with mean \((n+1)\log r\), so for \(B\) larger than an absolute threshold the certificate probability is \(O(e^{-c_2n})\) uniformly in \(a,w,B\). The finitely many small values of \(n\) are absorbed in the constant.

Take the geometric mean of the two upper bounds and sum over \(n\ge0\). The probability that any starting band issues a certificate ending at \(w\) is \(O(\exp(-32B/w^3))\). For \(0<v\le1/2\) choose \(v<w<1.02v\) so that all partition endpoints are continuity points for the limiting process. Such an endpoint exists since the intensity on every compact interval is finite. Take \(B=M/(2r^3\cdot30\cdot4^3)\) for \(M\) large enough. The extraction bound and \(w<1.02v\) prove (1).

Each compact exponent interval has finite expected count by the single-band theorem. An infinite total cubic sum would force the sum below every \(v>0\) to exceed \(C_0\), a probability tending to zero by (1). Integrability through \(1/2\) follows by integrating (1); the upper half has finite expected count from the ordinary high-mark law. For each individual limiting process, monotone convergence applied to the complements now proves the asserted convergence in mean.
