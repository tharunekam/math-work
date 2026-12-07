# Centre averaging recovers first-order mass and a different denominator law

Assume the ordinary totient-ratio CDF has finite positive derivative \(d\) at \(x\in(0,1)\). Put \(h=1/H,\ \delta=(\log H)^{-1/4}\), and draw a uniform centre \(Y\) on \([x-\delta,x+\delta]\), independently of the ordinary prime bits. Let \(m=\prod_{p\le H}p^{B_p}\), \(R_m=\varphi(m)/m\), and \(E=\{H(R_m-Y)\in I\}\) for any fixed bounded interval \(I\) of positive length.

Then
\[
 \Pr(E)\sim d\,|I|/H,\qquad
 \log m/\log H\mid E\quad\Longrightarrow\quad Z,\qquad
 \mathbb E e^{-sZ}=\exp\left[\int_0^1(e^{-su}-1)\frac{du}{u}\right]
       \quad(s\ge0).                                                     \tag{1}
\]
In particular, a fixed positive fraction of the averaged fine hits have \(m\le H^{1/2}\). Every fine hit at the original centre \(x\) has \(m\gg_x H/\log H\) for all large \(H\), by the finite-upper-density separation. The two experiments have the same first-order total mass and disagree by a positive amount on a denominator event. Thus replacing the weighted origins in real-successor-prime-excess.md by centres smoothed on this scale cannot preserve the pointwise denominator restriction.

## Averaging the marked measure

Take \(P_0=\delta^{-3}\) and \(m_0=\prod_{p\le P_0}p^{B_p}\). Write \(A_0=\{|R_{m_0}-x|\le\delta\}\). The loss in the ratio from this prefix to the full product is bounded by \(\sum_{p>P_0}B_p/p\), whose mean is at most \(\sum_{n>P_0}n^{-2}\ll\delta^3\). The same loss controls the difference from \(R_m\). With error probability \(O(\delta^{3/2})=o(\delta)\), both are within \(t=\delta^{3/2}\) of \(R_{m_0}\). The full law of the collars of width \(O(t+h)=o(\delta)\) at either \(x\pm\delta\) is \(o(\delta)\). This follows from differentiability at \(x\) by subtracting the two cumulative expansions at fixed sign; each remainder is uniform \(o(\delta)\). It follows that \(\Pr(A_0)\sim2d\delta\) and the analogous collars for the prefix masses also have probability \(o(\delta)\).

For fixed bits, \(Y\) must lie in \(R_m-hI\). Its conditional chance is exactly \(h|I|/(2\delta)\) if this interval lies inside the uniform range, is zero if disjoint, and is between these bounds on the endpoint collars. Consequently, uniformly over every measurable event \(B\) of the prime bits,
\[
 \Pr(B,E)=\frac{h|I|}{2\delta}\big(\Pr(B,A_0)+o(\delta)\big).
\]
The same absolute error works for all \(B\) by the preceding symmetric-difference and collar estimates. Thus the bit law conditioned on the averaged fine hit is within \(o(1)\) total variation distance of the bit law conditioned on \(A_0\). In the latter law **all bits above \(P_0\) have their unconditioned joint product law**.

Since \(\mathbb E \log m_0=\sum_{p\le P_0}(\log p)/p=O(\log P_0)\), Markov's inequality gives \(\Pr(\log m_0>\epsilon\log H)=o(\delta)\) for each fixed \(\epsilon>0\). So \(\log m_0/\log H\to0\) in the averaged conditional probability. For \(P_0<p\le H\) the logarithm of the unconditional Laplace transform of their normalized log product is
\[
 \sum_{P_0<p\le H}\frac{e^{-s\log p/\log H}-1}{p}+o(1).
\]
The logarithmic expansion error is \(O(\sum_{p>P_0}p^{-2})=o(1)\). On \(H^a<p\le H\), ordinary Mertens partial summation gives the integral over \(a\le u\le1\). The omitted low primes contribute \(O(sa)\) by \(\sum_{p\le H^a}(\log p)/p\ll a\log H\); let \(a\downarrow0\). This proves (1), including existence of the indicated limit, which is the sum of the points of a Poisson process of intensity \(du/u\) on \((0,1]\).

A direct positive leakage bound avoids any assertion about continuity of this limit law. Under \(A_0\), suppress all marks in \((H^{1/8},H]\), with probability tending to \(1/8\). Independently the normalized log product in \((P_0,H^{1/8}]\) has mean \(1/8+o(1)\). Markov gives probability at least \(1/2-o(1)\) that it is at most \(1/4\); the small-prefix normalized log already tends to zero. Hence the conditional probability of \(m\le H^{1/2}\) has lower limit at least \(1/16\). At the unperturbed centre, the finite-upper-density inequality \(m|R_m-x|\gg1/\log(2m)\) and \(|R_m-x|\ll_I1/H\) preclude all such labels.

## The range of the obstruction

The same conclusions hold for every \(\delta\downarrow0\) with \(\log(1/\delta)=o(\sqrt{\log H\,\log\log H})\). To see this put \(A=\log H,\ L=\log(1/\delta)\) and \(Z_0=\log m_0/(3L)\). For \(s\ge1\), independence and convexity on \([0,1]\) give
\[
 \mathbb E e^{s Z_0}\le
 \exp\left[(e^s-1)\sum_{p\le P_0}\frac{\log p}{3Lp}\right]
 \le \exp(Ce^s).
\]
For \(z=\epsilon A/(3L)\to\infty\), use \(s=\log z\) to get \(\Pr(Z_0>z)\le\exp[-z\log z+O(z)]=o(e^{-L})\). Indeed \(A\log(A/L)/L^2\to\infty\) by the stated bound on \(L\). This replaces the elementary small-prefix Markov estimate; \(h=o(\delta^{3/2})\) and all other steps still hold. The result does not by itself give a positive leakage fraction at every fixed-power perturbation \(\delta=H^{-b}\). Conversely for a single ordinary fine window the derivative transfers unaveraged comparable-width windows at centres \(x+O(1/H)\). A parent of accuracy \(T\) changes its inverse prime \(Q_n=R_n/(R_n-x)\) under that perturbation by order \(T^2/H\) when \(T/H\to0\). This is just the target offset size for a child of accuracy \(H\); if it is polynomially subunit, comparable-width perturbations do not average a full prime-unit cell. The intermediate perturbation range requires additional arithmetic control.

## Exact reduction at a fixed power

For a fixed \(0<b<1\), take \(\delta=H^{-b}\), \(P=H^b=\delta^{-1}\), \(m_b=\prod_{p\le P}p^{B_p}\), \(A_b=\{|R_{m_b}-x|\le\delta\}\). The conditional law of all the prefix bits through \(H\) given the randomly centred fine hit \(E\) is \(o(1)\) in total variation from the law conditional on \(A_b\). In that law the bits on \((H^b,H]\) are independent of the earlier conditioned bits, with their ordinary distribution.

Here one needs the linear-cutoff endpoint transfer used in sharp-reciprocal-defect-law.md: under the derivative assumption, at scale \(s=1/P\) the full event \(X\in x+sJ\) and the prefix event \(R_{m_b}\in x+sJ\) have symmetric difference \(o(s)\) for each fixed bounded interval \(J\). The same comparison at the still finer cutoff \(H>P\) follows by the identical late-tail argument (mean omitted loss \(O(1/(H\log H))=o(s)\)). The proof is worth distinguishing from an unconditioned Markov bound: independent tails \(W\) in additive log coordinates and the local prefix bound \(O(r)\) for radii \(r\ge s\) show that \(\Pr(\text{full hit}, W>\epsilon s)=o(s)\). For \(W\le\epsilon s\), a difference can occur only in fixed endpoint collars of width \(O(\epsilon s)\), with \(\epsilon\downarrow0\) after the limit. The same argument bounds \(\Pr(\text{prefix hit},W>\epsilon s)\) by independence and the \(O(s)\) local prefix bound. Applying the two transfers on slightly narrower and wider \(\delta\)-windows controls the \(O(h)\)-collars from the average over \(Y\) exactly as above and proves the stated total-variation comparison.

Consequently the Laplace transform at \(s\ge0\) of the normalized log height \(\log m/\log H\) under \(E\) differs by \(o(1)\) from
\[
 \mathbb E\!\left[e^{-sb\log m_b/\log P}\mid A_b\right]\,
 \exp\left[\int_b^1(e^{-su}-1)\frac{du}{u}\right].
\]
The upper increment has an atom of limiting weight \(b\) at zero, by the unconditioned void on \((H^b,H]\). If the coarse conditional normalized log height is at most \(K\) with probability bounded below along any subsequence \(P_j\to\infty\), choose \(b<\min(1,1/(2K))\) and \(H_j=P_j^{1/b}\). At least \(b\) times this lower bound, up to \(o(1)\), leaks into the forbidden fine sector \(m\le H_j^{1/2}\) after centre averaging. In particular preserving the true denominator floor for the averaged fine law at *every* fixed power \(b\) would force \(\log m_b/\log P\to\infty\) in coarse conditional probability. No such escape, or tightness in the opposite direction, is asserted here.
