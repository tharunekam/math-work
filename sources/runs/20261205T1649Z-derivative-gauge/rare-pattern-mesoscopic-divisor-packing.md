# A joint bound for rare prime patterns and independent mesoscopic divisors

The basic denominator-spacing argument also appears in `arithmetic/rational-window-dense-divisors-and-large-marks.md` for a rational moving target. Here Bernoulli deletion converts it into a probability bound that retains a rare-event factor at arbitrary real centres.

Let \(X=\prod_p(1-1/p)^{B_p}\) be the ordinary Euler ratio, where the independent bits have \(\Pr(B_p=1)=1/p\). The same statements apply to any finite prefix containing the designated primes. Fix \(x\in(0,1)\), a bounded interval \(I\), \(H\to\infty\), and \(E_H=\{X\in x+I/H\}\). Let \(\mathcal B\) be any event on a designated set of prime bits, and \(\mathcal A\) be a disjoint set of primes. Suppose \(1\le W_0\le W_1\). Then
\[
 \Pr(E_H,\mathcal B,\exists w\in[W_0,W_1]\ \text{made of selected }\mathcal A\text{-primes})
 \ll_{x,I}\Pr(\mathcal B)\frac{1+W_1^2/H}{W_0}.                    \tag{1}
\]
There is no independence assumption between the fine hit and either of the two events.

Indeed, upper-bound the indicator of having such a divisor by their count and delete each \(w\) from its marked configuration. The probability ratio on insertion is \(1/\varphi(w)\). After deleting \(w\), the bits determining \(\mathcal B\) are unchanged. For each residual configuration with ratio \(r\), all successful \(R_w=\varphi(w)/w\) belong to \((x+I/H)/r\). For \(H\) sufficiently large, a successful hit requires \(r\ge x/2\) and \(R_w\ge x/2\), since both factors are at most one. Thus this interval has length \(O_{x,I}(1/H)\) and each insertion odds satisfies \(1/\varphi(w)\le2/(xW_0)\). Distinct squarefree Euler ratios are distinct rationals: after canceling common prime labels, the largest remaining prime is present in exactly one denominator and divides no factor in the other numerator or denominator. Distinct rationals with denominators \(\le W_1\) have spacing at least \(1/W_1^2\). There are at most \(O_{x,I}(1+W_1^2/H)\) eligible insertions per residual, even if restrictions on prime sizes are dropped. Integrating the residual probability on \(\mathcal B\) proves (1).

In particular if \(\mathcal A\subset[2,Y]\) with \(Y\le\sqrt H\), any selected \(\mathcal A\)-product \(\ge\sqrt H\) supplies a divisor in \([\sqrt H/Y,\sqrt H]\): multiply successively to the first time the lower endpoint is reached. Hence
\[
 \Pr(E_H,\mathcal B,\log D_{\mathcal A}\ge\tfrac12\log H)
       \ll_{x,I}YH^{-1/2}\Pr(\mathcal B).                            \tag{2}
\]
The bound also holds if the \(\mathcal A\)-selection contains a divisor in that interval even when its full product is smaller than \(\sqrt H\).

## Forbidden coexistence in the actual fine-hit law

Fix \(A>0\), \(0<\alpha<1/2\), \(P=(\log H)^A\), and \(Y=H^\alpha\). Write \(D_{\le P}\) for the small marked product and \(D_{(P,Y]}\) for the disjoint middle marked product. For \(s>0\),
\[
 \Pr(\log D_{\le P}\ge s A\log H)\le H^{-s+o(1)}.
\]
To verify this, \(Z=\log D_{\le P}/\log P\) has \(\mathbb E e^{tZ}\le\exp(Ce^t)\) for \(t\ge1\), by independence, convexity, and \(\sum_{p\le P}(\log p)/p\ll\log P\). The stated event requires \(Z\ge z=s\log H/\log\log H\); taking \(t=\log z\) gives the result. Apply (2) to this event. Uniformly in the centre on compact interior intervals,
\[
 \Pr\!\left(E_H,\ \log D_{\le P}\ge sA\log H,\
                    \log D_{(P,H^\alpha]}\ge\tfrac12\log H\right)
 \ll_{x,I} H^{-1/2+\alpha-s+o(1)}.                                   \tag{3}
\]
For \(s>1/2+\alpha\) this is \(o(H^{-1})\). This is a pointwise estimate for simultaneous occupation of two sets of actual marks; averaging the centre is unnecessary.

If \(F'(x)=d\in(0,\infty)\), let \(m\) be the product through \(H\) and condition on \(E_H\) with \(|I|>0\). Suppose along a subsequence that \(\log m/\log H\to\infty\) in this conditional probability. Then for every fixed \(A,\epsilon>0\), along that subsequence
\[
 \Pr\!\left(\log D_{\le(\log H)^A}/\log H>A/2+\epsilon\mid E_H\right)
       \longrightarrow0.                                             \tag{4}
\]
The crude unconditioned Rankin estimate divided by \(\Pr(E_H)\sim d|I|/H\) gives the cap \(A+o_{\Pr}(1)\) for these small primes. For any fixed \(\alpha>0\), the number of marked primes in \([H^\alpha,H]\) is conditionally tight. Partition into finitely many narrow exponent bins; high-factorial-all-cutoff-tangents.md gives their Poisson upper tails above a fixed rank threshold, and the top range uses the ordinary conditional Poisson theorem. Their normalized height contribution is therefore tight as well. Under the escape hypothesis, the intervening product \(D_{(P,H^\alpha]}\) consequently exceeds \(\sqrt H\) with probability tending to one. Use (3) with \(s=1/2+\epsilon/A\), \(0<\alpha<\min(1/2,\epsilon/A)\), then divide by the fine-hit probability.

Estimate (4) reduces the part of the available large-deviation budget that a polylogarithmic prefix can use if its total conditional height escapes. It leaves open escape carried by bands above every fixed polylogarithm and below every fixed power of \(H\).

## A height cap without an escape hypothesis

For every fixed \(A>1\), set \(P=(\log H)^A\) and \(D=\prod_{p\le P}p^{B_p}\). Uniformly for each fixed \(u>1/2\),
\[
 \Pr(E_H,\log D\ge u\log H)
 \ll H^{-1/2-(u-1/2)/A+o(1)}.                                  \tag{5}
\]
Choose a divisor \(w\) of \(D\) between \(\sqrt H/P\) and \(\sqrt H\) by the same greedy construction. After deleting \(w\), the residual configuration necessarily has its small-prime product at least \(H^{u-1/2}\). Sum the eligible insertion weights only on this post-deletion event. The spacing argument in (1) bounds the sum by \(O_{x,I}(P/\sqrt H)\) times the ordinary probability of that event. The Rankin estimate with \(s=(u-1/2)/A\) proves (5). The post-deletion formulation permits the event on the surviving primes to refer to the same prime range as \(w\).

If \(F'(x)=d>0\) and \(I\) has positive length, (5) gives
\[
 \Pr\left(\log D>\left((A+1)/2+\varepsilon\right)\log H
                 \,\middle|\, E_H\right)\ \longrightarrow\ 0
 \qquad(\varepsilon>0).
\]
This cap applies whether the full conditional height is tight or escapes. Under the additional escape hypothesis the earlier argument gives the sharper \(A/2+\varepsilon\) cap.

