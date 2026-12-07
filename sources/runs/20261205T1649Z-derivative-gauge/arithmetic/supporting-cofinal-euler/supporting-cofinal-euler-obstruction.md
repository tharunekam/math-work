# All-scale failure of the distinct-prime factorial bound at genuine Euler supporting points

Let \(R=\prod_p(1-1/p)^{B_p}\) with independent ordinary bits \(\Pr(B_p=1)=1/p\). Its law is \(\mu\), its CDF is \(F\), and \(0<x<1\). Write \(h=1/H,\ L=\log H,\ \ell=\log L,\ T=H^{\ell^{-1/4}}\). Set \(E_H=\{x+h<R<x+2h\}\), \(N_H=\sum_{L^{1/50}<p\le T} B_p,\ k=\lfloor 2\ell/5\rfloor,\ M_k=\mathbb E\binom{N_H}{k}\).

Fix \(d>0\). At every interior local minimum \(x\) of \(F(z)-dz\),
\[
 \liminf_{H\to\infty}\ell^{-1}\log\frac{H\,\mathbb E[{\bf1}_{E_H}\binom{N_H}{k}]}{M_k}
 \ge J(\theta),\quad \theta={49\over50\log2},\quad
 J(t)=t\log t-(t-2/5)\log(t-2/5)-2/5.                                  \tag{1}
\]
Such minima exist in every open subinterval of \((0,1)\). The rate \(J(\theta)=0.0756911\ldots\) exceeds the proposed \(I=J(7/5)=0.0710611\ldots\). The failure occurs at every large horizon in the liminf sense, for the same fixed Euler law and point. The full ordinary derivative at these supporting minima is undetermined.

## A one-sided high-prime bound

Assume only that for fixed \(A\ge0,\ C,\rho>0\),
\[
              \mu((x,x+s])\le Cs(1+\log(1/s))^A\qquad(0<s<\rho).          \tag{2}
\]
Put \(N^+=\sum_{T<p\le H^3}B_p\). For each fixed \(K,\epsilon>0\),
\[
 H\Pr(E_H,\ N^+\ge K\ell/\log\ell)\le L^{A-K+o(1)},\qquad
 H\Pr(E_H,\ N^+\ge\epsilon\ell)\le\exp[-(\epsilon+o(1))\ell\log\ell].     \tag{3}
\]

Partition \(\log p/L\) between \(\ell^{-1/4}\) and 3 into consecutive bands with endpoints \(a,1.02a\), clipping the last and assigning boundary primes once. Give each band threshold \(m_a=\lceil B\max(1,a^{-3})\rceil\), with sufficiently large absolute \(B\). There are \(O(\log\ell)\) bands, and \(D_H=\sum_a(m_a-1)=O_B(\ell^{3/4}+\log\ell)\) by geometric summation. At either threshold \(s\) in (3), let \(k_0=\lceil s\rceil-D_H\sim s\). It exceeds every \(m_a\) eventually. Every pattern with \(N^+\ge s\) contains a \(k_0\)-subset whose lowest occupied band contains at least its threshold. Take the first band reaching threshold. Discard earlier marks, retain \(m_a\) there and fill from that band or above. At most \(D_H\) marks were discarded.

Sum the products \(\prod_a\binom{N_a}{n_a}\) over admissible multiplicities of total size \(k_0\). For a prescribed distinct subset \(S\), let \(R_S=\prod_{p\in S}(1-1/p)\). Clearing its marked bits and dropping the required new zero bits gives
\[
 \Pr(E_H,\ S\text{ marked})\le\prod_{p\in S}(p-1)^{-1}\Pr(R R_S\in(x+h,x+2h)).
\]
The residual on the right has the ordinary full law. The positive sum can now allow repeated labels, divided by \(\prod_a n_a!\). Enlarge each band to all complete dyads meeting it. The total prime odds in each enlargement are uniformly bounded by Mertens: the endpoints are between \(H^a/2\) and \(2H^{1.02a}\), and \(\ell^{-1/4}L\to\infty\).

In any resulting list of dyads \([Q_i,2Q_i)\), sample independently from normalized prime odds, set \(Q=\min Q_i\), and write \(w(p)=\log(p/(p-1))\). A hit forces the cleared residual into \((x,x+C_x(k_0/Q+h)]\), because clearing only increases the ratio and the total inserted log-jump is \(O(k_0/Q)\). For \(Q>H\), (2) immediately gives a hit upper \(O_x((1+k_0)L^A/H)\).

For \(Q\le H\) the probability that \(Z=\sum_i Qw(p_i)\) belongs to any interval of length \(C_xQ/H\) is \(O_x(Q/H)\). We detail the uniformity. Apply the dyadic normalized prime-odds estimate of uniform-conditioned-cubic-height.md, equation (2), whose separate math audit is uniform-conditioned-cubic-height-audit.md. Its bound on the characteristic function at \(\zeta Q_iw(p)\), for \(Q_i^{1/20}\le|\zeta|\le Q_i^{A'}\), is
\[
 C(\log(2Q_i))^C \exp[-c\log Q_i/(1+A')^2].
\]
The fixed arithmetic source gives the type I and type II reductions from the uniform Vinogradov estimate (Tao, 254A Notes 5, Theorem 2(ii)). For \(Q^{1/4}\le|\xi|\le H^4\), use the \(m_a\) factors in the lowest occupied band only. Their \(Q_i\) and \(Q\) lie between \(H^a/2\) and \(2H^{1.02a}\). Thus \(|\zeta|=Q|\xi|/Q_i\ge Q_i^{1/20}\) uniformly, since \(1.25>1.02(1+1/20)\). It is at most \(Q_i^{C_1/a}\) for an absolute \(C_1\). Each used factor saves \(\exp(-c_1 a^3 L)\), even with the log prefactor since \(a^3L\ge L\ell^{-3/4}\gg\ell\). Choosing \(B\) large gives modulus \(\le H^{-7}\) for the tuple transform throughout this frequency range. Other independent factors have modulus \(\le1\).

At \(V=Q^{1/4}\) one minimum-dyad factor gives \(O(1/V)\) mass to every interval of length \(1/V\) in \(Qw(p)\). Its inverse prime interval lies in an interval of length \(O(Q^{3/4})\); the Brun–Titchmarsh upper bound and full-dyad PNT give the assertion including clipped endpoints. Smoothing with \(V K_0(V\cdot)\) for a Schwartz kernel whose Fourier transform is compactly supported and equals 1 near \([-1,1]\) gives uniformly bounded density. Further convolution with arbitrary probability measures preserves the bound. Convolve also with a fixed nonnegative smooth unit bump at width \(\eta=Q/H\) which is positive throughout the test interval after translation and fixed enlargement. Omitting the coarse kernel changes the smoothed density by \(o(1)\): the Fourier difference below \(V\) vanishes, between \(V\) and \(H^4\) its integral is \(O(H^4H^{-7})\), and its higher tail is \(O(\int_{H^4}^\infty(1+\eta u)^{-3}du)=o(1)\) since \(\eta\ge H^{-1}\). This proves the fine interval bound. Given the residual \(R\), the admissible interval for \(Z\) has length \(Q\log((x+2h)/(x+h))=O_x(Q/H)\). Multiplying the bound by the residual probability under (2) gives \(O_x((1+k_0)L^A/H)\) on every dyad list.

Undo the odds normalization and sum multiplicities. The exponential multinomial identity gives total normalized upper
\[
 O_x((1+k_0)L^A)\,(C_2\log\ell)^{k_0}/k_0!.
\]
This proves (3) by Stirling since \(\log(k_0/(e C_2\log\ell))\sim\log\ell\). All constants and the starting scale may depend on the fixed point and its right envelope.

## From supporting mass to the exact complementary law

At a local minimum of \(F(z)-dz\) with \(d>0\), the upper left density is finite. Equation (2) in affine-subsequential-tangents.md gives \(\int_{(1/R,s_0]}d\mu(x+s)/s=O_x(\log R)\). Summing consecutive dyadic shells inside \((0,r]\) gives (2) here with \(A=1\). Equation (7) there gives \(\mu((x+h,x+2h))\gg_x h\) at every large \(H\), and the same note proves existence of supporting minima in every interior open interval. The one-sided separation and rank notes yield \(|\varphi(v)/v-x|\ge c_x/(v\log^2(2v))\) for every squarefree \(v\).

For an arbitrary initial ordered prefix \(v\), the rank proof restarts as follows. If a final ratio above \(x\) comes within \(e\), stop at the first prefix with gap at most \(2e\). Before the stop the remaining reciprocal sum is at least half the current gap. Some next block of \(j\ge1\) primes has largest member at most \(C_x j^2 v\log^2(2v)\), writing \(v\) for the current prefix: the contrary contradicts the reciprocal-sum bound after summing \(j^{-2}\). Put \(u_i=\log(2v_i)\), where \(i\) counts primes advanced since the restart. Then \(u_{i+j}\le(j+1)u_i+j(2\log u_i+2\log j+O_x(1))\). First bound \(1+u_i\le(1+u_0)C_x^{i+1}\). Divide the original recurrence by \(2^{i+j}\), use \(j+1\le2^j\), and sum at distinct block starts. The normalized errors are \(O_x(1+\log(1+u_0))\) in total. By separation at the stop, \(\log(1/e)\ll_x 2^r\log(2v)\) for the initial \(v\) and \(r\) subsequent primes. The case of an immediate stop obeys this bound as well.

On \(E_H\) the prefix through \(H^3\) lies between \(x+h\) and \(x+3h\) apart from an unconditional \(O(H^{-2})\) event by the \(O(H^{-3})\) mean omitted reciprocal sum. The prefix through \(L^{1/50}\) has log denominator \(O(L^{1/50})\) deterministically by Chebyshev. The restarted rank bound forces \(\theta\ell-O_x(1)\) marks in between. Applying (3) with any \(K>1\), we have \(N_H\ge\theta\ell-K\ell/\log\ell-O_x(1)\) with conditional probability \(1-o(1)\) given \(E_H\). Multiply by the lower binomial on this event. Independence gives \(M_k\le A_H^k/k!\) for \(A_H=\sum_{L^{1/50}<p\le T}1/p=\ell+O(\log\ell)\). The normalized log ratio of this lower binomial to the upper for \(M_k\) tends to \(\int_0^{2/5}\log(\theta-u)du=J(\theta)\). This proves (1). Strict increase of \(J\) here and \(\log2<7/10\) give \(J(\theta)>I\).

The distinct-tuple Palm identity for the ordinary product identifies \(H\mathbb E[{\bf1}_{E_H}\binom{N_H}k]/M_k\) exactly with \(H\Pr(E_H)\) in the specified forced-\(k\)-subset complementary law. Thus no cofinal bound with exponent \(\delta<I\) can hold throughout the class with finite upper left density, the logarithmic right envelope, and positive lower mass on every translated window. A proof at finite-positive-derivative points must distinguish these points from genuine supports. The unrestricted derivative question remains open.

## Sources and checks

All W28 sources are pinned on tharunekam/math-work at 75db6c62b8028996d48d920382ce1817cb315d59, in runs/20261205T1649Z-derivative-gauge under the W28 worker. Blob c33108fae473d2adbbe175281f9006035230089f proves the supporting mass and envelope; 052f4305f5f8d278fcffdd648743909de22f1840 and bbc58057358e9cff5afc320e42b7fc00ba7bc072 give separation and ordered rank; 0ce6ce6cb47aa1dab4304945437586cb1e5c44e5 and 8cb35e061cc22344a41dd3629804e4929510f441 are the uniform prime-odds estimate and audit; cb980c0982cbab09c4c2594ad31ef50b8b0662f4 is the original fixed complementary factorial condition. External Vinogradov source: https://terrytao.wordpress.com/2015/02/07/254a-notes-5-bounding-exponential-sums-and-the-zeta-function/ .

Run node check-supporting-cofinal-euler.cjs for finite extraction, exact clearing inequalities and rational enclosures of the exponents.
