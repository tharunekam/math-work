# A positive logarithmic cost for coupling the actual conditional prime marks

Let \(R=\prod_p(1-1/p)^{B_p}\) with independent ordinary \(\Pr(B_p=1)=1/p\). Set \(L=\log H,\ \ell=\log L,\ T=H^{\ell^{-1/4}}\), \(\mathcal P_H=\{L^{1/50}<p\le T\}\) and \(E_H=\{x+1/H<R<x+2/H\}\) for \(0<x<1\). Suppose for fixed positive \(b,d,D\) that
\[
 |\varphi(v)/v-x|\ge b\,v^{-d}\quad\text{for all squarefree }v,\qquad
             \Pr(E_H)\ge H^{-D}.                                           \tag{1}
\]
The conclusions apply along any sequence of horizons with the stated mass bound. Write \(Q_H\) for the ordinary conditional law given \(E_H\). At finite positive ordinary derivative points (1) follows from cylinder separation \(\gg_x1/(v\log(2v))\); genuine lower supporting points also satisfy it with the one-sided separation \(\gg_x1/(v\log^2(2v))\). Both allow \(d=2\).

**Theorem.** For each fixed \(C\ge1\) there is \(c(C,d)>0\) such that, in *every* coupling of the mid-band marks from \(Q_H\) with independent comparison bits \({\bf1}_{p\in S_C}\) of means \(\min(1,C/p)\),
\[
 \Pr\big\{\#\{p\in\mathcal P_H:B_p=1,\ p\notin S_C\}\ge c(C,d)\ell\big\}\longrightarrow1.       \tag{2}
\]
The error is uniform over couplings. Even an arbitrarily large fixed intensity increase leaves a positive fraction, depending on \(C,d\), of the logarithmic count unaccounted for.

## Counting gaps simultaneously

This argument starts with the W28 coordinator's common-mask observation that a prime interval empty of \(S_C\) gives simultaneous rational approximations to all its subproducts. We count a positive density of disjoint empty intervals and charge earlier prime logarithms across every interval they affect.

Fix \(B\ge2\), enlarged below, and write \(P_i=\exp(B^i)\). Put \(Y_i=(\sum_{p\in S_C,p\le P_i}\log p)/\log P_i\) and \(Z_i={\bf1}_{S_C\cap(P_i,P_{i+1}]=\varnothing}\). The independent increments \(W_i=(\sum_{p\in S_C,P_{i-1}<p\le P_i}\log p)/\log P_i\) have means and variances at most \(A_C\), uniform in \(B\ge2\), by \(\sum_{p\le z}\log p/p\ll\log z\) and \(\sum_{p\le z}\log^2p/p\ll\log^2 z\). Since \(\sum_i\operatorname{Var}(W_i)/i^2<\infty\), the square-integrable martingale convergence theorem and Kronecker's lemma give \(\limsup J^{-1}\sum_{i\le J}W_i\le A_C\) almost surely. The relation \(Y_i=B^{-1}Y_{i-1}+W_i\) gives \(\limsup J^{-1}\sum_{i\le J}Y_i\le2A_C\).

Choose \(M\ge16(A_C+1)\) independently of \(B\), then fix \(B>2d(2M+1)+4\). Mertens gives \(\pi_i=\mathbb E Z_i\to B^{-C}\) for fixed \(B\). The variables \({\bf1}_{Y_i\le M}(Z_i-\pi_i)\) are bounded martingale differences since the gap bits are fresh after \(P_i\); the same variance argument shows their partial sums are \(o(J)\) almost surely. For \(J=\lfloor\ell/\log B\rfloor\) put
\[
            \mathcal I_H=\{i:L^{1/30}\le\log P_i,\quad P_{i+1}\le T\}.
\]
Its first index is \(J/30+O(1)\) and its last \(J-O_B(1+\log\ell)\). At most \((1/8+o(1))J\) of all initial indices have \(Y_i>M\). Subtract the martingale partial sums at both endpoints. Thus almost surely for all large \(H\)
\[
       \#\{i\in\mathcal I_H:Y_i\le M,\ Z_i=1\}\ge B^{-C}J/4 .              \tag{3}
\]
Also \(\sum_{p>P_{i+1},p\in S_C}1/p\le P_{i+1}^{-1/2}\) eventually almost surely by Markov and Borel–Cantelli. These statements involve only the comparison marginal.

Extend any mid-vector coupling by sampling the complete true conditional mask given its mid bits and adding the independent comparison bits outside the band. Since
\[
 \mathbb E\exp\left(T\sum_{p>T} B_p/p\right)
 \le \exp\big((e-1)T\sum_{p>T}p^{-2}\big)\ll1
\]
under the ordinary law, the tail under \(Q_H\) is at most \((D+2)L/T\) with probability \(1-O(H^{-2})\). Denote by \(\mathcal E\) the true mid-band marks outside \(S_C\), by \(r\) their number, and by \(U_i=\sum_{p\in\mathcal E,p\le P_i}\log p/\log P_i\). We may assume \(r\le\ell\).

Take any good index in (3). If it contains no extra mark in \((P_i,P_{i+1}]\), the true pattern is empty there. If also \(U_i\le M\), its true prefix \(v\) through \(P_i\) has \(\log v\le 2M\log P_i+O(L^{1/50})\le(2M+1)\log P_i\). The last term bounds every possible low mark by Chebyshev and is uniform on \(\mathcal I_H\). Truncating above the gap changes the ratio by at most the reciprocal sum of the omitted marks. Thus
\[
 |\varphi(v)/v-x|
 \le 2/H+P_{i+1}^{-1/2}+r/P_{i+1}+(D+2)L/T
 \le 4P_i^{-B/2}.
\]
For the last inequality \(P_{i+1}\le T,\ L/\sqrt T\to0,\ P_i\ge\exp(L^{1/30})\). This contradicts (1) because \(B/2>d(2M+1)\), uniformly eventually.

Every good index therefore has either an in-interval extra mark or \(U_i>M\). The intervals are disjoint. Each extra contributes at most \(B/(B-1)\) to \(\sum_i U_i\), by the geometric decay after the first endpoint at least that prime. Consequently at most \(r(1+B/[M(B-1)])\le2r\) indices are charged. Equation (2) follows with \(c=B^{-C}/(16\log B)\). Both exceptions used only the marginal laws, which proves the uniformity.

## Predictable excess and relative entropy

Reveal only the mid primes in increasing order and let \(q_p=Q_H(B_p=1\mid\text{earlier mid bits})\). Use fresh independent uniforms to sample the bits by threshold \(q_p\) and the comparison indicators simultaneously by \(C/p\) (all mid primes exceed \(C\) eventually). Then the extra count \(Z\) has compensator \(A=\sum_p(q_p-C/p)_+\). Iterating the conditional Bernoulli generating function shows \(\mathbb E e^{tZ-(e^t-1)A}\le1\). With \(t=1\) the probability of \(Z\ge c\ell,\ A\le c\ell/2\) is at most \(\exp[-c(1-(e-1)/2)\ell]\). Hence
\[
                Q_H\{A\ge c\ell/2\}\to1.                                  \tag{4}
\]
The same conclusion holds for the filtration exposing all prime bits before each mid prime: sample that complete history with the uniform thresholds, then apply (2) to the resulting coupling.

For any reference \(V_H\) on the mid vector with sequential probabilities at most \(C/p\),
\[
                  D(Q_H^{\rm mid}\Vert V_H)\ge \eta_{C,d}\ell               \tag{5}
\]
for all sufficiently large \(H\) and some \(\eta_{C,d}>0\). Use the mid-only filtration and the chain rule for relative entropy. For \(t>0\) the variational inequality gives \(\mathrm{kl}(q\Vert a)\ge t(q-a)_+-a(e^t-1-t)\): use the test \(tB_p\) when \(q>a\), and nonnegativity otherwise. A positive posterior history impossible for the reference already gives infinite divergence. Now \(\sum C/p=(C+o(1))\ell\), and (4) gives \(\mathbb E A\ge(c/2-o(1))\ell\). Take sufficiently small \(t>0\).

In particular if \(\mathbb E_{Q_H}N_H\ge(\theta-o(1))\ell,\ \theta>1\), independently marking with \(\theta/(p-1+\theta)\le\theta/p\) has likelihood \(\theta^{N_H}/\mathbb E_{P_1}\theta^{N_H}\) relative to the ordinary mid law \(P_1\), and log normalizer \((\theta-1+o(1))\ell\). Equation (5) implies
\[
 D(Q_H^{\rm mid}\Vert P_1)\ge[\theta\log\theta-\theta+1+\eta_{\theta,d}-o(1)]\ell.
\]
At the derivative candidates and true supporting points, \(\theta=(49/50)/\log 2\) is available from the companion factorial argument. The strictly positive additional term concerns the arrangement of the marks.

## The fixed complementary law itself

Let \(\Pi_H\) be the exact mixture that forces a size \(k=\lfloor2\ell/5\rfloor\) subset \(S\subset\mathcal P_H\) with mass proportional to \(\prod_{p\in S}1/p\), then samples its complement from the ordinary law. This is the union of \(S\) with a completely independent ordinary mask. The desired cofinal bound is \(H\Pi_H(E_H)\le L^\delta,\ \delta<I=(7/5)\log(7/5)-2/5\).

Put \(\mathcal A_H=\{L^{1/50}<p\le U\},\ U=\exp(\sqrt L)\). The unconditioned \(\Pi_H\) union on this earlier band has sequential probabilities at most \(2/p\), uniformly on possible histories. After revealing the preceding *forced* bits, let \(r\le k\) choices remain in \(W\), with \(w_j=1/j\). If \(r>0\), then
\[
 r e_r(w_W)=\sum_{|D|=r-1}w_D\sum_{j\in W\setminus D}w_j
 \ge e_{r-1}(w_W)(\sum_{j\in W}w_j-(r-1)\max_{j\in W}w_j).
\]
The forced probability is \(w_p e_{r-1}(w_{W\setminus p})/e_r(w_W)\), so is bounded by \(r w_p\) divided by the bracket. The weight above \(U\) is \((1/2+o(1))\ell\); \(r\max w_j=o(\ell)\). Hence that probability is \(\le(4/5+o(1))/p\), or zero if \(r=0\). Union with ordinary bits adds at most \(1/p\); the tower rule gives the same bound after exposing just the union history.

If \(\Pi_H(E_H)\ge H^{-D'}\) for fixed \(D'>0\), apply the previous gap counting and entropy proof to the posterior \(\Pi_H(\cdot\mid E_H)\) on \(\mathcal A_H\). The indices \(L^{1/30}\le\log P_i,\ P_{i+1}\le U\) now number \((1/2-1/30+o(1))J\). Removing the \((1/8+o(1))J\) high-\(Y_i\) indices and using the same martingale gives at least \(B^{-C}J/8\) good gaps. The tail above \(U\) for the union is bounded by the ordinary tail plus the deterministic \(k/U\) from forced primes. Its posterior upper is \(((D'+2)L+k)/U\) with probability \(1-O(H^{-2})\). All other arguments are unchanged. With the true unconditioned early Palm union as reference and \(C=2\), we have obtained
\[
             D(\Pi_H^{\mathcal A}(\cdot\mid E_H)\Vert\Pi_H^{\mathcal A})
                   \ge\eta(d)\ell                                          \tag{6}
\]
for some fixed \(\eta(d)>0\).

For an early pattern \(a\), write \(w_H(a)=\Pi_H(E_H\mid a)\). Bayes' formula gives exactly
\[
 -\log\Pi_H(E_H)=D(\Pi_H^{\mathcal A}(\cdot\mid E_H)\Vert\Pi_H^{\mathcal A})
          +\mathbb E_{\Pi_H(\cdot\mid E_H)}[-\log w_H(a)] .                 \tag{7}
\]
Zero-\(w_H\) patterns have zero posterior probability. At the derivative candidates and supporting minima, the companion paper gives \(H\Pi_H(E_H)\ge L^{J(\theta)-o(1)}\), with \(J(\theta)=0.0756911\ldots\). Thus
\[
       \exp\{\mathbb E_{\Pi_H(\cdot\mid E_H)}\log w_H(a)\}
                 \ge H^{-1} L^{J(\theta)+\eta(d)-o(1)}.                    \tag{8}
\]
This locates an extra necessary power in the residual geometric-mean window probability after only the early union bits have been exposed. Conversely, a cofinal upper for this geometric mean at exponent \(\delta+\eta(d)\), for some \(\delta<I\), suffices for the original cofinal implication by (6)–(7); cofinally many horizons with \(\Pi_H(E_H)<H^{-2}\) already suffice directly. This residual upper is open.

The common-mask observation is credited to the W28 coordinator. All earlier physical separation and window definitions are pinned on W28 at 75db6c62b8028996d48d920382ce1817cb315d59. The companion argument and its finite checks are in tree ecbcd44b7f1e14e70110f14f1811b7fc58cd0008. Run node check-common-mask-positive-density.cjs to check exact finite gap charging, conditional forced intensities, and equality of the independent-union and factorial Palm measures.
