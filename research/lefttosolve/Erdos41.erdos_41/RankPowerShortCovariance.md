# Short physical sums have nondegenerate conditional covariance for every fixed set of rank powers

Fix \(h\ge2,D>0,d\ge1\), and rank-parity composition \(kB+lC\) with \(k+l=h+1,\ k\ge1\) (swap to cover \(k=0\)). On any sufficiently long ordinary integer \(B_h\) prefix \(0\le a_i\le Di^h\), choose a squarefree word \(U\) of this composition uniformly. Form its physical sum \(Z\) and the vector
\[
       Y=\left(\sum_{i\in U}i/n,\ \sum_{i\in U}(i/n)^2,\ldots,
                              \sum_{i\in U}(i/n)^d\right).
\]
There exists \(c=c(D,h,d,k,l)>0\) such that
\[
        \mathbb E\,\operatorname{Cov}(Y\mid Z)\succeq c I_d .
\]
More precisely, for every unit real coefficient vector \(\lambda\), at least \(\eta n^{h+2}\) pairs of fully squarefree short words have exactly the same physical sum and \(|\lambda\cdot(Y-Y')|>\delta\), for positive constants independent of \(\lambda\), \(n\), and the row. In particular this includes the cubic rank weight on a true \(B_3\) prefix, for which the sitewise growth exponents alone are inconclusive. The analogous physical-power assertion weighs powers of \(a_i\); this result instead uses powers of the rank, including any linear combination.

## A hereditary obstruction to fitting a single rank power by physical height

For each fixed real \(p>0\) there are positive \(\xi,\zeta\) such that on every sufficiently large such prefix of rank \(m\), even after discarding at most \(\xi m\) of the even-ranked sites, no affine function of physical \(a_i/m^h\) approximates \((i/m)^p\) with maximum error at most \(\zeta\) on all the remaining even ranks. Constants here depend on \(p,D,h\).

If this fails, take \(m\to\infty\), \(o(m)\) discarded even ranks and uniform errors tending to zero. The physical range of the surviving sites is bounded above by \(D\) and below by a fixed positive constant in normalized coordinates: \(\gg m\) distinct sites require diameter \(\gg_h m^h\) by ordinary \(h\)-sum packing. The rank marks at the extreme surviving ranks have a difference tending to one. Hence the fitted slopes are bounded, bounded away from zero, and positive eventually. Take convergent slopes and intercepts. The increasing quantile functions \(i/m\mapsto a_i/m^h\) admit a subsequence convergent at continuity points of a monotone limit \(Q\). The regular even-rank grid after deleting \(o(m)\) ranks remains asymptotically uniform, so \(Q(t)=b+c t^p\) almost everywhere, \(c>0\). For example, bracket each given continuity point by surviving even ranks on both sides approaching it. Monotonicity and continuity of the candidate right side fix the whole quantile on \(0<t<1\).

The prefix hypothesis and \(h\)-sum packing give
\[
          c_h t^h\le Q(t)\le Dt^h,\qquad 0<t<1 .
\]
For the lower bound use the \(\binom{i+h-1}{h}\) distinct \(h\)-sums of the first \(i\) sites in an interval of length at most \(ha_i\). Thus \(b=0\) and \(p=h\) is the only exponent still possible.

For \(p=h\), the limiting normalized site measure \(\mu\) would have density a positive constant times \(x^{1/h-1}\) near zero. Every genuine \(B_h\) physical weak limit here satisfies
\[
        \mu^{*(h-1)}*\widetilde\mu \ \le\ (h-1)!\,dx .
\]
Indeed, at the finite level remove tuples whose negative summand equals any positive summand, losing \(O_h(m^{h-1})\) out of \(m^h\) ordered tuples. Every remaining integer signed label has at most \((h-1)!\) presentations: use the crossed \(h\)-sum equality and the disjoint positive and negative support in each individual tuple. The physical lattice spacing after scaling is \(1/m^h\). Testing intervals and passing to the weak limit gives the density bound. On the proposed power law, restrict all \(h-1\) positive sites to \([r,2r]\) and the last site to an interval of length \(\epsilon\) about their sum. For \(C_h\epsilon\le r\le c_0(h,c)\) these events have mass \(\gg\epsilon\), because the first factor has mass \(\gg r^{(h-1)/h}\) and the last contributes \(\gg \epsilon r^{1/h-1}\). Summing over disjoint geometric \(r\)-shells (in the first positive variable) gives \(\gg\epsilon\log(1/\epsilon)\) in a signed interval of length \(2\epsilon\), a contradiction. This proves the hereditary fit obstruction for every \(p>0\).

## Converting nonaffinity into exact high-order physical witnesses

On any allowed surviving even subrow \(G\) of the \(m\)-prefix reduce \(\xi\) if necessary so \(|G|\gg m\). Its true \(h\)-sums have size \(\gg m^h\) and its physical diameter is at most \(Dm^h\). The [single terminal fixed-composition buffer](SingleTerminalColourBuffer.md) supplies an order \(s=s(D,h)\), independent of \(m,G\), such that if all equal physical \(s\)-words had mark discrepancy \(\le\zeta\), all site marks would be uniformly that close to a physical affine function. Apply the contrapositive with marks \((i/m)^p\). There is a true equal word pair of length \(s\) entirely on \(G\) with absolute mark discrepancy \(>\zeta\). A relation of smaller length is padded with the same surviving sites to length \(s\). This step permits repetitions and common sites. The final short comparison theorem excludes them.

## The transfer for observables with a nonconstant tangent at the origin

Let \(F:[0,1]\to\mathbb R\) be bounded and continuous; subtract a constant so \(F(0)=0\). It suffices that, for some \(p>0\) and nonzero real scales \(e(\alpha)\to0\) as \(\alpha\downarrow0\),
\[
       \sup_{0\le u\le1}|F(\alpha u)/e(\alpha)-u^p|\longrightarrow0.
\]
Then the short-discrepancy assertion holds for this fixed \(F\), with \(Y_F=\sum_{i\in U}F(i/n)\). For a polynomial whose first nonzero Taylor term is \(c t^p\), simply take \(e(\alpha)=c\alpha^p\). The displayed condition also covers other profiles directly whenever their indicated uniform rescalings are known.

Use the dense restricted-sum proof in [ShortRankMarkVariance.md](ShortRankMarkVariance.md). Its constant \(K_*\) for the central quantized bins depends only on \(D,h,k,l\): after dividing \(F\) by a proposed short discrepancy threshold \(\delta\) and flooring separately on sites, a short word incurs total rounding error \(<h+1\) regardless of the scale or values of \(F\). Fix \(M>K_*^{2s}\). Select **finitely** many successively smaller internal proportions \(\alpha_j>0\) within the range of the uniform rescaling above. Choose them so that the intervals \([\zeta |e(\alpha_j)|/3,\ 3s|e(\alpha_j)|]\) are disjoint and have gaps between them. This is possible since \(e(\alpha)\ne0\) tends to zero. Choose \(\delta>0\) afterwards so the gaps and the lower endpoints remain separated even after applying an error \(s\delta\) in each direction.

If at most \(\eta n^{h+2}\) true squarefree short comparisons have \(F\)-discrepancy \(>\delta\), the previous central-bin construction produces a physically injective right set \(S'_0\) of size \(\asymp n^h\) and leaves all but \(O_{D,h}(\sqrt\eta\,n/\epsilon_0)\) left vertices with at most \(\epsilon_0 |S'_0|\) bad neighbors, where \(\epsilon_0=1/(8sM)\). This is the original full \(h\)-word right set, before intersecting the neighborhoods. Choose \(\eta\) small enough that all the discarded left vertices together number less than \(\xi\min_j\alpha_j n/2\). At each \(m_j=\lfloor\alpha_j n\rfloor\), apply the preceding hereditary high-order test to the remaining even sites. The resulting exact comparison has \(F(i/n)\)-discrepancy in absolute value between \(\zeta|e(\alpha_j)|/2\) and \(2s|e(\alpha_j)|\). Indeed compare \(F(i/n)\) uniformly to \(e(\alpha_j)(i/m_j)^p\); use continuity to replace \(m_j/n\) by the fixed \(\alpha_j\), and choose the rescaling approximation error below \(\zeta/(8s)\). All finitely many floors in \(m_j\) are harmless for sufficiently large \(n\).

Orient these witnesses to have positive total discrepancy. Their quantized vertical gaps remain distinct. At most \(2sM\) good vertices are needed for them, so the intersection of their good right neighborhoods retains at least half of the right set. The restricted vertical-fibre inequality in the companion gives at most \(K_*^{2s}/2\) possible positive gaps, contradicting the \(M\) constructed ones. We have proved the asserted positive count at the actual short order for \(F\).

Finally every unit direction in the degree-\(d\) polynomial space has a nonzero lowest power, so this applies to every direction separately. A sup-norm change \(\varepsilon\) in \(F\) changes the difference of two short word marks by at most \(2(h+1)\varepsilon\). Each fixed direction therefore has an open coefficient neighborhood sharing half its discrepancy threshold and its positive counting lower bound. A finite cover of the unit sphere makes both constants and the starting rank uniform. In each short physical fibre there are at most \(n\) words and there are \(O(n^{h+1})\) words in total, so the count yields the claimed matrix inequality by the pairwise formula for conditional variance.

For the real 20-site Singer row, the native verifier separately enumerates its 2,025 squarefree two-red/two-blue quartics. They give 1,946 physical labels and 81 unordered equal-sum pairs. For the three normalized rank powers the exact conditional variance matrix is positive definite. After clearing the common denominator and the separate powers of 20, its successive principal minors are 11,380, 531,003,136 and 12,539,965,691,022,336. The receipt gives the full matrix and normalization. This finite check is independent of the asymptotic argument. Uniform positivity here concerns each fixed finite polynomial space; the bound is allowed to depend on that space.