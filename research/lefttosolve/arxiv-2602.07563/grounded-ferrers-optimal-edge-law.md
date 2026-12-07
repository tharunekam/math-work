# Individual optimal edge costs from a grounded Ferrers tree determinant

Let \(1\le k\le m,n\). Choose the unique optimum size-\(k\) matching in an iid rate-one exponential \(m\)-by-\(n\) array and list its edge costs in uniformly random order. The following construction gives their **joint law**, including tests with different marks on different edges. The scalar sum yields the physical death queue with the two board dimensions interchanged. The marked joint law yields an all-orders transpose identity for that queue.

Write \(a=m-k,\ b=n-k\). For \(a,b>0\), independently draw the gaps \(s_{i+1}-s_i\) of rates \((a+i)(n-i)\), \(0\le i\le k\), where \(s_0=0\) and \(s_{k+1}=W\). Let \(p(t)=\#\{i:1\le i\le k,\ s_i\le t\}\) and \(H(t)=at+\sum_{i=1}^k(t-s_i)_+\). Conditionally on these starts and \(W\), draw independent unit exponentials \(E_i\) and set
\[
 t_i=\min\{W,H^{-1}(H(s_i)+E_i)\},\qquad D_i=t_i-s_i .
\]
Apply a uniform random permutation to the \(D_i\). These are the desired costs. If \(b=0<a\), use only gaps \(0\le i<k\), take \(W=\infty\), and run all tags to death. If \(a=b=0\), set \(s_1=0,W=\infty\), using only the positive-rate gaps \(1\le i<k\). If \(a=0<b\), one can transpose, or start directly at \(s_1=0\) and retain the last finite gap as justified below.

The exponentials here use the physical, unnormalized edge-cost coordinate. A mark \(z_i\) multiplies \(D_i\). The common normalized mark corresponding to the original disk is \(z_i=(mn/k)u\).

## Fixed support and dual distances on a strict rectangle

By symmetry condition on the diagonal edges \(1,\ldots,k\) being optimal. Its probability is \(1/N\), \(N=\binom mk\binom nk k!\). Denote their costs by \(d_i\). Add \(a\) dummy columns, one for each unused row, and \(b\) dummy rows, one for each unused column. All real-to-dummy and dummy-to-real entries are zero, and dummy-to-dummy edges are forbidden. Every feasible perfect assignment in the padded square restricts to exactly \(k\) real edges. For the chosen completion of the diagonal, take the graph of replacement costs: the arc from matched pair \(v\) to matched pair \(w\) has length given by the entry in row \(v\), column \(w\), less the matched cost of \(v\). A cheaper alternative exists exactly when a directed cycle has negative length, by decomposition of permutations into cycles.

Contract the zero-length complete graph of the unused-row pairs to a vertex \(U\), and that of the unused-column pairs to \(V\). Parallel random arcs retain their labels. After deleting the harmless forced zero loops, the arcs are as follows.

| Arc | Length | Multiplicity |
| --- | --- | --- |
| \(i\to j,\ i\ne j\) | \(X_{ij}-d_i\) | \(1\) |
| \(U\to j\) | unused-row entry in column \(j\) | \(a\) |
| \(i\to V\) | unused-column entry in row \(i\), less \(d_i\) | \(b\) |
| \(U\to V\) | entry outside all chosen rows and columns | \(ab\) |
| \(i\to U\) | \(-d_i\) | one copy suffices |
| \(V\to j\) | \(0\) | one copy suffices |

A negative closed walk after contraction lifts to a negative closed walk before contraction by using zero arcs in the collapsed components. On the optimal cell take shortest-path distances from \(U\), with distance zero at \(U\), distance \(t_i\) at \(i\), and \(W\) at \(V\). Write \(s_i=t_i-d_i\). The deterministic arcs give \(0\le s_i\le t_i\le W\). Equalities at \(s_i=0\) and \(d_i=0\) have probability zero. Indeed a shortest simple path to \(i\) does not use an arc out of \(i\), so its length does not use \(d_i\), and the diagonal entries have densities. The equality \(t_i=W\) is allowed and is realized by the deterministic arc \(V\to i\).

Generic shortest paths form an out-tree. To see the relevant genericity, work after contracting the fixed zero components. A simple path from \(U\) cannot return to \(U\), so it uses no deterministic \(i\to U\). It uses at most one deterministic departure from \(V\). Its random arcs specify their original entries, with distinct coefficient \(+1\). Two simple paths to the same vertex with the same random arcs have the same order: these arcs form one chain or two chains separated by the forced deterministic departure from \(V\). Thus any genuine tie between distinct candidates is a nontrivial linear equality in independent continuous costs. The same argument comparing a path to \(i\) with one to \(V\) explains the deterministic ties at \(W\). Ties between distinct strictly interior \(t_i\)'s have zero probability.

Partition by the tree of tight shortest paths. Fix the diagonal costs. Each random tree-edge cost equals the corresponding potential difference plus its original row offset. Ordering tree edges parent before child gives unit absolute Jacobian from those costs to the free potentials. Tree nodes with \(t_i=W\) use the fixed arc \(V\to i\), and contribute no potential variable. Each off-tree exponential integrates over its permitted tail, and each tree-edge exponential gives the density at the same threshold when that threshold is nonnegative. Conversely, tight tree edges and feasible off-tree inequalities recover the chosen distances along every tree path. Hence the combined exponential weight, including diagonal densities, is
\[
 \exp\!\left[-\sum_{ij}(t_j-s_i)_+
        -a\sum_j t_j-b\sum_i(W-s_i)-abW\right]
 =\exp\!\left[-\int_0^W(a+p(t))(b+q(t))\,dt\right],
 \quad q(t)=\#\{i:t_i>t\}.
 \tag{1}
\]
Replacing \(d_i\) by \(s_i\) has unit absolute Jacobian, also for a pinned \(t_i=W\). On a boundary stratum with pinned set \(J\), the free measure is \(dW\,\prod_i ds_i\,\prod_{i\notin J}dt_i\). Sum these measures over all \(J\).

## The determinant at fixed intervals

Contract \(V\) with its forced children \(J\). Order the \(h=k-|J|\) interior endpoints by increasing \(t_j\) and place \(V\) last. A formerly pinned index \(i\) now has coordinate \(f_i=f_V\). For an interior endpoint the grounded incoming Laplacian with \(f_U=0\) is
\[
 (Lf)_j=(a+p_j)f_j-\sum_{s_i\le t_j}f_i,\qquad p_j=p(t_j).
\]
The last row equals \(b[(a+k)f_V-\sum_{i=1}^k f_i]\). These formulas allow self loops, whose two contributions cancel. The directed matrix-tree theorem makes \(\det L\) the number of admissible labeled tight out-trees rooted at \(U\). A parallel arc counts as a different available random entry. Contracting the pinned edges is bijective for out-trees that contain them.

Divide the last row by \(b\). The resulting operator sends the constant vector to \(a\) times itself. In first differences \(g_j=f_{j+1}-f_j\), with \(f_{h+1}=f_V\), its induced operator is upper triangular. Indeed
\[
 \Delta(L'f)_j=(a+p_j)g_j+
 \sum_{t_j<s_i\le t_{j+1}}(f_{j+1}-f_i).
\]
Every newly included index has endpoint at or after \(t_{j+1}\), and accordingly the last sum involves only later differences. Consequently
\[
 \boxed{\det L=ab\prod_{j=1}^h(a+p_j).} \tag{2}
\]
This also holds when \(h=0\). The value depends on the endpoint order but is independent of the pairing of start and end times consistent with \(s_i\le t_i\). In particular, the central paths with many interior deaths enter with this exact determinant.

## Independent spacings and conditional edge costs

Combine (1), (2), and the support conditioning factor \(N\). Since
\(\int_0^W(a+p)(b+q)=bH(W)+\sum_iH(t_i)\), the endpoint measure for tag \(i\) at fixed starts and \(W\) is
\[
 (a+p(t))e^{-H(t)}\,dt\quad(s_i<t<W),
 \qquad e^{-H(W)}\delta_W .
\]
Its total mass is \(e^{-H(s_i)}\). After normalization these are independent endpoints of the stated censored hazards. The remaining start density is \(Nab\exp[-bH(W)-\sum_i H(s_i)]\) on the labeled starts. Sort them, multiplying by \(k!\). On the gap after \(i\) starts the exponent has rate \((a+i)(b+k-i)\), since \(b+k-i\) of the terminal or future-start contributions remain. The identity
\[
 Nab\,k!=\prod_{i=0}^k(a+i)(n-i)
\]
gives independent normalized exponential gaps. The labeling order is uniform. This proves the joint law for arbitrary bounded measurable edge tests, before any common spectral specialization.

If \(b=0<a\), remove vertex \(V\). There are no pinned endpoints and no \(W\)-variable. The same grounded Laplacian has determinant
\[
 a\prod_{j<k}(a+p_j)=\frac{a}{a+k}\prod_{j\le k}(a+p_j).
\]
Now integrate each endpoint over \((s_i,\infty)\). Sorting starts gives \(k\) gaps of rates \((a+i)(k-i)\), \(0\le i<k\). Their product is \(N k!\,a/(a+k)\). The origin-to-first-start gap has no effect on the differences \(D_i\).

For \(a=b=0\), use only the \(k\) matched vertices. Average over a uniformly chosen root for the shortest paths and work modulo translation. One may change the gauge from a fixed root potential equal to zero to the minimum start equal to zero: on each fixed minimum-start ordering this is an integral linear change of gauge with unit absolute Jacobian for fixed diagonal costs. The ungrounded incoming Laplacian kills constants; in ordered differences its diagonal is \(p_1,\ldots,p_{k-1}\). The sum of its rooted cofactors is the coefficient of the linear term in \(\det(\lambda I+L)\), namely \(\prod_{j<k}p_j\). Its root average is therefore \(k^{-2}\prod_{j\le k}p_j\). The independent endpoint laws follow by the same integration. The sorted initial density has normalizer \((k!)^2/k^2=\prod_{1\le i<k}i(k-i)\).

There is also a direct way to obtain the orientation \(a=0<b\). Use rational continuation of the marked queue as follows. For fixed \(k,b>0\), assign marks \(z_i\le0\). The finite first-event sum for the random permutation of tags is rational in \(a\), with its initial costless stage omitted; it is continuous at \(a=0\), since all stages from the first birth onward have positive exit rates. Its transposed version is also rational in \(a\). The identity above gives equality at every positive integer \(a\), so it extends to \(a=0\) after deleting any removable endpoint factors. In the transposed construction the terminal horizon rate approaches zero, while every positive population still has a positive death rate. The final stage therefore converges to running until extinction, as in the already proved case \(b'=0<a'\). A costless empty stage absorbs, so creates no denominator singularity. Multivariate Laplace uniqueness gives the law in the remaining orientation, which is obtained by setting \(s_1=0\) and retaining the final censoring time. The continuation argument alone is sufficient here.

## A path identity with distinct spectral marks

Use the birth order \(1,\ldots,k\), then symmetrize over permutations of the marks. In stage \(i\) with active set \(S\), the horizon rate in the physical cost coordinate is \((a+i)(n-i)\), and each labeled death rate is \(a+i\). The realized reward rate for mark vector \(\mathbf z\) is \(\sum_{\ell\in S}z_\ell\). Hence every holding uses the resolvent denominator
\[
 (a+i)(n-i+|S|)-\sum_{\ell\in S}z_\ell .
\]
The horizon adds the next tag, or censors all tags if \(i=k\); deaths remove the specified tag. With the endpoint conventions above, the fully symmetrized value satisfies
\[
 \boxed{\mathrm{Sym}\,\Phi_{a,b}(z_1,\ldots,z_k)
       =\mathrm{Sym}\,\Phi_{b,a}(z_1,\ldots,z_k).}
\]
This is a rational identity, first proved for nonpositive real marks by the joint law and transposition of the original board. It constrains sums of complete paths across all interior death layers, even for distinct spectral variables. On common marks it recovers the scalar transposition symmetry. Neither this duality nor the positive single-tree determinant supplies a sign for an angular coefficient of a **pair** of complex paths. The original full-disk assertion remains open.

As a physical check on the marks, when \(k=m=n=2\) the fixed diagonal wins exactly when \(X_{12}+X_{21}\ge d_1+d_2\). The resulting normalized diagonal density is \(2e^{-2(d_1+d_2)}(1+d_1+d_2)\). In the interval construction the second tag has an independent rate-two lifetime. The first tag contributes one rate-two holding and adds another independent rate-two holding with probability \(1/2\). The random labeling yields exactly the same density.

The construction also evaluates a single randomly selected optimum edge at every rank. Conditional on its birth index \(r\), all other tag deaths may be integrated out. At stage \(i\) its next relevant event has rate \(\lambda_i=(a+i)(n-i+1)\), independently of whether the tag dies or advances. For \(i<k\) its advance probability is \((n-i)/(n-i+1)\), while at \(k\) either event ends its contribution. Thus its transform is
\[
 \frac{1}{n-r+1}\left[
 \sum_{t=r}^{k-1}\prod_{i=r}^t\frac{\lambda_i}{\lambda_i-z}
 +(n-k+1)\prod_{i=r}^k\frac{\lambda_i}{\lambda_i-z}\right].
\]
Average over \(1\le r\le k\). This gives the physical marginal directly from the same antidiagonal factors that occur in the scalar independent deconvolution, with no independence assumption on the optimum edges.

Gilles Mordant uses rooted shortest-path dual potentials and a triangular Ferrers determinant in the study of square assignments with uniform entries. The strict-rectangle calculation here uses exponential tails, two surplus nodes, censored intervals, and a grounded determinant. The scalar death queue and the unit-disk question are those of the archived derivation from Wästlund. No priority or full-target claim is made. [Mordant, arXiv:2608.05123](https://arxiv.org/abs/2608.05123). [Wästlund, arXiv:2602.07563](https://arxiv.org/abs/2602.07563).
