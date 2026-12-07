# A positive proportion of exact short sums disagree macroscopically on rank

Fix \(D>0,\ h\ge2,\ k+l=h+1,\ k\ge1,\ l\ge0\). Let \(A=(a_1,\ldots,a_n)\) be an ordinary \(B_h\) row with \(0\le a_i\le Di^h\) throughout the prefix. Use rank-parity colors \(B,C\). There exist constants \(\eta,\delta>0\) depending only on \(D,h,k,l\) such that at every sufficiently large \(n\) the following holds. At least \(\eta n^{h+2}\) unordered pairs of squarefree words of composition \(k B+l C\) have equal physical sum and
\[
       \left|\sum_{\text{first word}}i-\sum_{\text{second word}}i\right|
                          >\delta n .
\]
The two words in every pair have disjoint supports. At least \(c n\) pairs can be selected with the entire \(2h+2\) supports mutually disjoint. This uses only the original short length \(h+1\), including the red-blue quartic when \(h=3\). The order \(n^{h+2}\) is also the upper bound for all genuine comparisons by signed \(B_h\) completion.

If a squarefree word of this composition is chosen uniformly, the expected conditional variance of its normalized sum of ranks, *conditional on its exact integer physical sum*, is bounded below by a fixed positive constant. The result concerns all finite prefixes satisfying the cap, with no assumptions on compatibility beyond their last rank.

## A vertical fibre estimate from a dense restricted sumset

Let \(Y,W\subset \mathbb Z^2\) be finite nonempty sets, and suppose the first-coordinate projection of \(Y\) is injective. Let \(D_W\) count the distinct **positive** \(v\) with \((0,v)\in W-W\). Then
\[
             2D_W |Y|^2\le |Y+W|^2 .
\]
For each such \(v\), use one realizing pair in \(W\) and translate it by all points of \(Y\). At least \(|Y|\) different horizontal coordinates in \(Y+W\) now carry that vertical difference. A column containing \(m\) points supplies at most \(\min(D_W,\binom m2)\le m\sqrt{D_W/2}\) distinct required differences. Summing the column bound proves the inequality. The factor \(1/2\) for positive differences is asymptotically sharp: take \(Y\) a singleton and the vertical coordinates of \(W\) the powers of two in a single column.

In particular suppose \(S\) is physically injective and for a given vertex set \(V\) there is a common \(S'\subset S\) with \(|S'+V|\le K |S'|\). A nonempty minimizing subset \(Y\subset S'\) for adding \(V\) satisfies \(|Y+sV|\le K^s|Y|\) by [Petridis' inequality](https://arxiv.org/abs/1101.3507). Hence the number of positive vertical gaps at physical zero in \(sV-sV\) is at most \(K^{2s}/2\). We need no lower bound on the size of the minimizing subset.

## Selecting witnesses at finitely many internal ranks

The [longer, squarefree comparison theorem](RankMarkedLogarithmicGrowth.md) gives a fixed \(s=t+h\) and \(\gamma>0\) depending only on \(D,h\). At each sufficiently large prefix of size \(m\) there are at least \(\gamma m\) vertex-disjoint pure \(B\) comparisons of \(s\) words with positive rank discrepancies in \([hm,sm]\). Each comparison uses at most \(2s\) sites.

Write \(S_0\) for the physical sums of the \(h\)-words of composition \((k-1)B+lC\). The mark of each such word is also determined by its physical coordinate: ordinary \(B_h\) identifies the whole multiset including any repeats. There is \(b_h>0\) with \(b_h n^h\le|S_0|\le n^h\). For any resolution \(L>0\) mark each site by \(q_i=\lfloor i/L\rfloor\), and write \(S_0'\) for the set of marked pairs. Each \((h+1)\)-word rank sum divided by \(L\) exceeds its corresponding quantized sum by an amount in \([0,h+1)\).

The following choices avoid any dependence of the restricted growth constant on the resolution. There are at most \(((h+1)D+2)n^h\) physical short sums. Define
\[
    K_*=\max\{2,2(2h+7)((h+1)D+2)/b_h\},\qquad
    M=\lceil K_*^{2s}\rceil+2 .
\]
Let \(\rho=8(s+1)\), \(\alpha_j=\rho^{-j}\) for \(0\le j<M\), and \(m_j=\lfloor\alpha_j n\rfloor\). Take \(\delta>0\) so small that \(10s\delta\le h\alpha_{M-1}/2\), and set \(L=\delta n\). The intervals
\[
       [hm_j/L-s,\ sm_j/L+s]
\]
are positive and pairwise disjoint for all large \(n\). They contain the quantized rank discrepancies of the indicated long true comparisons at those internal prefixes.

## If most short differences were small

An edge is an ordered choice of distinguished \(b\in B\) and a physically unique \(w\in S_0\). It represents one short mixed word. A prescribed short multiset gives at most \(h+1\) edges, and every physical column contains at most \(n\) edges since each distinguished site determines the other physical \(h\)-sum. Distinct equal-sum short multisets cannot share a site by \(B_h\). There are \(O_h(n^h)\) short multisets with repeated sites, participating in at most \(O_h(n^{h+1})\) edge-pair comparisons. Comparisons of distinct edges representing the same multiset have zero rank discrepancy.

Suppose at most \(\eta n^{h+2}\) squarefree comparison pairs have discrepancy \(>\delta n\), with \(\eta\) to be fixed sufficiently small. For \(n\) large the total number of ordered edge-pair comparisons with this discrepancy, including repeated-site words, is \(O_h(\eta n^{h+2})\). Discard all physical columns with fewer than \(\sqrt{\eta}\,n\) edges. This loses \(O_{D,h}(\sqrt{\eta}\,n^{h+1})\) edges. In each remaining column of size \(r\), choose one central edge so that the number of edges differing in rank sum from it by more than \(\delta n\) is at most the number of bad ordered pairs in that column divided by \(r\). Discarding those outliers loses only \(O_h(\sqrt{\eta}\,n^{h+1})\) further edges.

The quantized output of every retained edge now belongs to a set \(R\subset\mathbb Z^2\) with at most \(2h+7\) vertical labels per physical column. This follows because its unrounded rank sum divided by \(L\) is within 1 of the central edge's and each quantization error is \(<h+1\). In particular \(|R|\le K_* |S_0'|/2\).

Put \(\epsilon=1/(8sM)\). Call a site of \(B\) good when at most \(\epsilon |S_0'|\) of its \(S_0'\)-neighbors were discarded. All but \(O_{D,h}(\sqrt\eta\,n/\epsilon)\) sites are good. Choose \(\eta>0\) after the earlier constants so that this last bound is less than \(\gamma\alpha_{M-1}n/2\). At each \(m_j\) at least one of the disjoint long witnesses consequently consists entirely of good sites. Keep one such witness per scale and let \(V\) be the set of marked vertices they use, at most \(2sM\) vertices. The intersection \(S'\subset S_0'\) of all their retained neighbor sets has at least \(|S_0'|/2\) points. We have \(S'+V\subset R\), hence \(|S'+V|\le K_*|S'|\). This selection uses a finite set of specially chosen vertices; it does not assert a complete rectangle for a positive fraction of all \(B\) vertices.

There are at least \(M\) distinct positive vertical gaps in \(sV-sV\) at physical zero, one in each of the pairwise disjoint intervals above. The vertical fibre estimate bounds their number by \(K_*^{2s}/2\), a contradiction. This proves the short comparison count.

For the matching, prescribing one site leaves at most \(O_h(n^{h+1})\) possible comparison pairs: choose \(h+1\) other signed slots, and proper signed \(B_h\) completion determines the remainder up to permutations. Greedy packing now gives the linear-sized family. For conditional variance, let \(\mathcal W\) be the squarefree words and let \(r_z\) count them at physical \(z\). The variance is the sum of all ordered squared normalized rank differences, each weighted by \(1/(2|\mathcal W| r_z)\). Since \(r_z\le n\) and \(|\mathcal W|\le n^{h+1}\), the discrepancy count gives the asserted positive lower bound.

More quantitatively, without any exceptional-word removal, the zero-fibre proof of [RankMarkedLogarithmicGrowth.md](RankMarkedLogarithmicGrowth.md) with marks \(\lfloor i/L\rfloor\) yields \(\gg_{D,h}n^h(\log(n/L))^{1/(2s+h)}\) distinct short marked sums for \(1\le L\le n/2\). In that argument retain the geometric prefix sizes greater than \(C_{h,s} L\) to overcome the floor error; bounded ratios are covered by the elementary \(h\)-sum lower bound. The positive-proportion theorem above needs the additional restricted-neighbor argument.

The native vertical-lemma verifier exhausts 64,386 choices of a physically injective test set \(Y\), a small \(V\), and \(W=V\) or \(2V\), and checks the sharp example through 24 sites. The earlier native rank census verifies the fully disjoint short comparisons on a true 20-site row. Those finite checks are separate from the uniform paper proof.