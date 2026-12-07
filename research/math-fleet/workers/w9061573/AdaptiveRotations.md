# Random rotations of delayed congruence blocks

## Statement

Fix finite blocks of distinct moduli, with one prescribed residue per modulus. Block \(j\) has period \(P_j\) equal to the least common multiple of its moduli and full periodic excluded set \(U_j\subseteq\mathbb Z/P_j\). Set \(b_j=|U_j|/P_j\). In each block translate all residues by a random \(T_j\bmod P_j\), keeping the original activation rule \(n\ge q\) for modulus \(q\).

**Theorem.** Suppose the conditional probability of each shift, given all previous phases, is at most \(C_j/P_j\), with \(C_j\ge1\) deterministic. If
\[
\sum_j C_j b_j\log(1+C_j)<\infty ,
\]
then almost surely the delayed union has natural density equal to the limit of its finite-block periodic densities. In particular the logarithmic density exists.

For constant \(C_j=C\) and \(S_J=\sum_{j>J} b_j\le1\), the delayed tail satisfies
\[
\mathbb E\sup_{N\ge1}\frac{|B_{>J}\cap[1,N]|}{N}\le C S_J(2+\log(1/S_J)).
\]
Use zero for the right side when \(S_J=0\).

If instead the conditional probability of each shift is at least \(c_j/P_j\), and \(\sum_j c_j b_j=\infty\), the delayed survivor set almost surely has natural density zero. Thus any uniform two-sided conditional bound settles both cases of \(\sum b_j\). The theorem tests a family of randomized counterexample constructions for Erdős #25. The universal root concerns every deterministic choice of phases and remains open.

## Maximal inequality

Let \(Y(n)\) be a stationary binary sequence with mean \(a\). Write \(M(Y)=\sup_{N\ge1}N^{-1}\sum_{n=1}^NY(n)\). Then
\[
\Pr(M(Y)>t)\le a/t,\qquad \mathbb E M(Y)\le a(1+\log(1/a)).
\]
For the first bound, cap the admissible window lengths at \(L\). Mark every start in \([1,H]\) admitting a window of mean greater than \(t\). Repeatedly select the earliest uncovered marked start and a witness window there. The disjoint windows cover all marked starts. Their total length times \(t\) is bounded by the number of ones in \([1,H+L]\). Take expectations, divide by \(H\), send \(H\to\infty\), then send \(L\to\infty\). Integrating \(\min(1,a/t)\) proves the second bound. Mean zero gives zero on both sides.

## Rejection sampling

Realize the conditional laws sequentially. If \(f_j\) is the density of the current phase against uniform given the past, propose independent uniform \(V_{j,0},V_{j,1},\ldots\bmod P_j\). Accept each trial with probability \(f_j(V_{j,\ell})/C_j\), using an independent coin. Each trial succeeds with conditional probability \(1/C_j\). The first accepted proposal has the required conditional law.

Write \(r_j=1-1/C_j\). For each fixed \(\ell\), let \(I_{j,\ell}\) indicate that the first \(\ell\) trials in block \(j\) failed. The pairs \((I_{j,\ell},V_{j,\ell})\) are independent **across blocks at this fixed layer**. Conditional on the complete randomness of earlier blocks, their distribution is always \(\mathrm{Bernoulli}(r_j^\ell)\otimes\mathrm{Unif}(\mathbb Z/P_j)\). This remains true when the conditional phase law depends on all earlier accepted shifts. Different layers may be dependent. Use \(r_j^0=1\).

For each layer \(\ell\) take the union of the full periodic sets \(U_j+V_{j,\ell}\) over \(j>J\) with \(I_{j,\ell}=1\). Its binary indicator sequence is stationary because joint uniform proposals in this layer are invariant under simultaneous translation, independently of their inclusion flags. Its mean is at most \(a_\ell=\sum_{j>J} b_j r_j^\ell\). Every accepted block appears in one layer, so the supremum of the delayed tail averages is bounded by the sum of these layer maxima.

For constant \(C>1\), take \(a_\ell=S_J(1-1/C)^\ell\). Summing the maximal bound, increasing in \(a_\ell\le1\), gives
\[
C S_J(1+\log(1/S_J))+C(C-1)S_J\log(1+1/(C-1))\le C S_J(2+\log(1/S_J)).
\]
For \(C=1\), only the first layer occurs.

For variable \(C_j\), put \(W=\sum_\ell a_\ell=\sum_{j>J} C_jb_j\), and take \(J\) large with \(0<W\le1\). Compare the probability vector \(a_\ell/W\) with \(w_\ell=1/((\ell+1)(\ell+2))\). The log-sum inequality gives
\[
\sum_\ell a_\ell(1+\log(1/a_\ell))
\le W(1+\log(1/W))+2\sum_\ell a_\ell\log(\ell+2).
\]
The geometric law \(r_j^\ell/C_j\) has mean \(C_j-1\), so Jensen bounds the last sum by \(\sum_{j>J} C_j b_j\log(1+C_j)\) before its coefficient 2. Consequently the expected maximum of the delayed tail tends to zero. The maxima decrease with \(J\), so their limit vanishes almost surely. Every finite delayed block union differs from its corresponding periodic union at only finitely many integers. Approximation by these finite unions proves the natural-density assertion.

## Divergent and adaptive-template cases

For a fixed profinite integer \(z\), conditional on all previous phases, the chance of \(z\in U_j+T_j\) is at least \(c_jb_j\). Its probability of escaping the first \(k\) blocks is at most \(\prod_{j\le k}(1-c_jb_j)\). Integrate over normalized Haar measure. The expected limiting survivor measure is zero, so almost surely it is zero. The upper natural density of the entire delayed survivor is bounded by every finite-prefix periodic survivor density and hence is zero.

If the templates themselves depend on previous outcomes, a separate summable criterion applies. Given the past, the single current periodic set with a uniform shift is stationary. Its expected maximal density under the biased shift law is at most \(C_j b_j(1+\log(1/b_j))\). If deterministic budgets \(0\le b_j\le\beta_j\le1\) satisfy \(\sum C_j\beta_j(1+\log(1/\beta_j))<\infty\), summing the per-block expected maxima proves uniform tail approximation even for adaptive templates. The divergent-case proof also permits adaptive templates with a deterministic lower bound in place of \(b_j\).

## Scope and prior comparison

The [common-translation result](https://erdosproblems.ai/wiki/research/erdos_25/translation_dynamics) studies a single profinite shift of a fixed system. The [compression estimates](https://erdosproblems.ai/wiki/research/erdos_25/compression_and_blocks) control a bounded number of early representatives per modulus. Here the phases may be chosen from a new, history-dependent law at every block, with unrestricted quotient range and no independence or coprimality of the periods. The quantitative bound measures the probability cost of finding an anomalous phase. For example, forcing a block family of total footprint \(S\) to exclude an \(\eta\) fraction at any arithmetic cutoff requires event probability at most \(CS(2+\log(1/S))/\eta\) under the stated rotation model.

The companion verifier checks the finite cyclic maximal inequality with exact fractions and checks the conditional proposal-layer law. The infinite conclusion follows from the maximal inequality and the approximation argument above.
