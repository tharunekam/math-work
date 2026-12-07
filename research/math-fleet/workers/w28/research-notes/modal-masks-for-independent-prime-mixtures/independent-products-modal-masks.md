# Independent Euler-bit mixtures collapse to lists of modal masks

Let \(Q\) be the prefix through \(Y=1/h\) of the ordinary Euler prime bits conditioned on \(Z=\sum B_p w(p)\in y+hI,\ w(p)=\log(p/(p-1))\). Assume the log CDF has a finite positive derivative at \(y\) and \(I\) is a bounded interval of positive length. Write \(H=\log Y\). If \(d_{\rm atom}(K)\) is the least TV error of a law on at most \(K\) complete masks and \(d_{\rm prod}(K)\) the least error of a mixture of at most \(K\) fully independent-bit products, then uniformly in \(K\),
\[
 d_{\rm prod}(K)\le d_{\rm atom}(K)\le 2d_{\rm prod}(K)+o(1).
\]
Every TV-consistent product mixture, even countably infinite, can be changed to a TV-consistent atomic law with exactly its original component weights. Its mixing entropy satisfies \(\liminf\operatorname{Ent}(\lambda)/H\ge0.329977319795919\) under the corrected W28 rank input specified below. Components allowing arbitrary dependence within an entire band require the separate physical-fiber analysis.

## Finite cube lemma

If \(E\subset\{0,1\}^n\) contains no Hamming neighbors, any product \(P\) with modal vector \(m\) satisfies \(P(E\setminus\{m\})\le P(E^c)\) and \(1-P(m)\le2P(E^c)\). Indeed, independently activate coordinate \(i\) with probability \(2\min(q_i,1-q_i)\), where \(q_i\) is its Bernoulli mean. On each active coordinate choose a fair bit independently; put all inactive bits at their mode, breaking ties arbitrarily. This generates \(P\). In every nonempty active subcube, pairing along one active bit bounds the fraction of \(E\) by \(1/2\). If \(p_0\) is the chance of zero activations, \(P(E\setminus\{m\})\le(1-p_0)/2\le P(E^c)\) and \(P(m)\ge p_0\).

Let \(M=\sum\lambda_lP_l,\ A=\sum\lambda_l\delta_{m_l},\ S=\{m_l\}\). For any target law \(q\) with \(q(E^c)=\delta\),
\[
 \mathrm{TV}(q,A)\le3\mathrm{TV}(q,M)+2\delta,\qquad
 q(S^c)\le2\mathrm{TV}(q,M)+2\delta .
\]
The first uses \(\mathrm{TV}(M,A)\le2M(E^c)\); the second uses \(q(E\setminus S)\le\mathrm{TV}(q,M)+M(E\setminus S)\le\mathrm{TV}(q,M)+M(E^c)\). The best law supported on a fixed \(S\) has error \(q(S^c)\). Uniform even parity in dimension \(n\) has one-point error \(1-2^{1-n}\), whereas the uniform product has error \(1/2\). Thus 2 cannot be decreased uniformly for general cube-independent events.

## The actual spatial event

Write \(T=Z-Z_Y\). Conditioning the ordinary prefix on \(Z_Y\in y+hI\) gives \(q_Y\) at TV distance \(o(1)\) from \(Q\); the prior full/finite hit events differ by \(o(h)\). This is in W28 stopped-prime-group.md and 6504f61ea1f377a1a0fd2f875066eedf37e7ded1. To recall the proof, the full hit has mass asymptotic to \(d|I|h\). For \(p>Y\) deleting a mark shifts it by \(O(h)\), so the odds formula and the fixed-enlargement ordinary derivative bound give posterior bit probability \(O(1/p)\). Hence \(E(T\mid\mathrm{hit})=O(h/H)\); the ordinary tail mean has the same bound. The finite hit has mass \(O(h)\) by independence of \(T\le h\). On either hit \(T>\epsilon h\) costs \(O(h/(\epsilon H))\). Otherwise disagreement implies the full sum is in \(\epsilon h\) endpoint strips, of mass \(O(\epsilon h)+o_\epsilon(h)\). Take the \(Y\)-limit then \(\epsilon\downarrow0\).

Fix \(C>|I|+2\). For \(Y/C\le p\le Y\), the mark also shifts the hit by \(O_C(h)\), giving posterior probability \(O_C(1/p)\). The sum over this fixed multiplicative band is \(O_C(1/H)\) by the prime upper bound. With \(Q\)-probability \(1-o(1)\) all those bits are absent and \(Z_Y\in y+hI\). These two measurable prefix conditions define \(E\). It has no Hamming neighbors: an excluded bit breaks the absence condition, and every remaining bit changes the sum by \(w(p)>1/p>C/Y>|I|/Y\). Thus the lemma applies with \(\delta=o(1)\). The same holds with the finite conditioning \(q_Y\). The ratio-coordinate version follows by log-linearizing the endpoints, using fixed endpoint strips and then shrinking them.

## Robust entropy comparison

A Shannon lower bound alone does not automatically transfer under TV convergence on a growing alphabet. Use \(J_Y(m)=-\log q_Y(m)/H\) on its finite support. A TV-consistent mixture supplies a modal law within \(\eta_Y=o(1)\) of \(q_Y\). For every \(t\ge0\) the weights at least \(e^{-tH}\) select at most \(e^{tH}\) modal masks. Their true mass on \(J_Y>t+\epsilon\) is at most \(e^{-\epsilon H}\). Therefore
\[
 \Pr_\lambda(-\log\lambda/H>t)\ge
 q_Y(J_Y>t+\epsilon)-\eta_Y-e^{-\epsilon H}.
\]
Integrating up to a fixed \(A\), sending \(Y\to\infty\), then \(\epsilon\downarrow0\) and \(A\to\infty\), gives the lower bound \(\sup_{A<\infty}\liminf E_{q_Y}\min(A,J_Y)\) on the normalized mixing entropy.

The prior mass of mask \(m=\prod_{p\le Y}p^{B_p}\) is \(V(Y)/\varphi(m)\), \(V(Y)=\prod_{p\le Y}(1-1/p)\). On the finite hit \(\varphi(m)/m=e^{-y}+O(h)\). The hit asymptotic and Mertens give \(J_Y(m)=\log m/H-1+O(\log H/H)\) uniformly in that window. The archived lower bounds applicable here are built from bounded finite-depth gains under this statistic. The BHP single-step ladder gives \(2723757/9553564=0.285103758\ldots\). The disjoint mixed-prime single/pair lower law gives 0.32256036004944. The corrected Gafni–Tao panels give 0.329977319795919. Precisely, at each fixed depth \(d\) a path contains at most \(2d\) removed primes; the nonnegative gains are \(2v-1\) or \(v+2u-1\) in current scale units. Their accumulated value before stopping is bounded by \(2d\). Residual separation gives \(\log m/H-1\) at least that bounded reward up to \(o(1)\) on the compactly cut rank paths; the zero reward is used before a first step. Thus a fixed truncation above \(2d+1\) preserves the lower estimate for every fixed-depth expectation. The rank lower laws first take \(Y\to\infty\), then exhaust boundaries and increase \(d\). This verifies the robust, truncated hypothesis rather than assuming continuity of Shannon entropy. The last coefficient uses Gafni–Tao Theorem 1.3, arXiv:2505.24017, via its replacement panels. The withdrawn Bazzanella-based wedge is not used.

Prior W28 sources are conditional-prefix-entropy.md, lower-laws-for-actual-top-prime-ranks.md, mixed-prime-ladder.md, mixed-top-rank-lower-law.md and gafni-tao-pair-kernel.md in runs/20261205T1649Z-derivative-gauge at 44c2df8a7d00923ab5ec38142ffe31468207e031. The earlier complete-mask exclusions and robust rewards now apply to all independent-bit mixtures. No upper on the list size at a candidate, nor an original derivative contradiction at \(3/4\) or \(5/8\), follows. Run node verify.cjs for exact finite checks.
