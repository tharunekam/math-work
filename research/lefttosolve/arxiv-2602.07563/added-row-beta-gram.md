# Added rows, a beta-distributed replacement threshold, and a surplus Gram

Fix \(1\le k\le n\). On a \(k\)-by-\(n\) iid rate-one exponential board let \(C\) be the optimum cost of a matching of size \(k\). For column \(j\) let \(c_j\) be the optimum cost of a size-\((k-1)\) matching on the same rows, avoiding \(j\), with empty cost zero at \(k=1\). Set
\[
 \theta_j=C-c_j,\qquad T=\sum_{j=1}^n\theta_j,\qquad P=e^{-T}.
\]
Write \(F_a(z)=\mathbb E e^{zC_{k,k+a,n}}\) with the unscaled physical mark \(z\). For every nonnegative integer surplus \(a\) and every integrable mark,
\[
 \boxed{\frac{F_a(z)}{\binom{k+a}{k}}=\mathbb E[e^{zC-aT}].} \tag{1}
\]
At positive real exponential marks, equality also holds for the extended nonnegative integrals, by the same conditioning proof. The beta distribution
\[
 P\sim{\rm Beta}(1,k),\qquad T\stackrel d=\max_{1\le r\le k}E_r,
 \qquad E_r\text{ independent rate-one exponentials} \tag{2}
\]
holds for every \(n\).

## The replacement event

The original optimum uses all \(k\) rows and a set of \(k\) columns. If \(j\) is used, deleting its matched edge leaves a feasible competitor for \(c_j\), so \(\theta_j\) is at least that edge cost. If \(j\) is unused, deleting the largest matched edge leaves a feasible competitor, so \(\theta_j\) is at least that largest cost. Thus \(0\le c_j\le C\) in every nonnegative array, even when \(n=k\), and
\[
                     (n/k)C\le T\le nC. \tag{3}
\]
For the lower estimate, sum the matched-edge lower bounds, then use that the largest matched edge costs at least \(C/k\). All thresholds are positive almost surely for exponential costs.

If just one new row \(r\) is introduced, the cheapest competitor using its entry in column \(j\) costs \(X_{rj}+c_j\), since its other \(k-1\) edges are available on the old rows and avoid \(j\). This addition improves the optimum precisely when some \(X_{rj}<\theta_j\).

Suppose any number of rows is added, and compare a cheaper size-\(k\) matching \(Q\) with the original optimum \(M\). Remove their common edges. The remaining disjoint alternating paths and even cycles have cardinality changes \(0,+1,-1\) relative to \(M\). Changes \(+1\) and \(-1\) occur in equal numbers. Pair these components arbitrarily, taking one of each sign in each pair, and keep every zero-change component by itself. Switching any group gives a valid size-\(k\) matching since its components are vertex-disjoint. At least one group improves the cost, by additivity. Every new row is uncovered by \(M\) and, if used in the difference, is an endpoint on a \(Q\)-edge. A cycle and a \(-1\) component have no such endpoint. A zero-change path has only one endpoint on a \(Q\)-edge. A \(+1\) path has two such endpoints, one a row and the other a column. Thus each group uses at most one new row. The cheaper group must use one because \(M\) was optimal on the base board. The one-new-row test therefore detects every improvement, including improvements initially presented via multiple new rows.

Conditionally on the original board, all added entries are independent rate-one exponentials. The probability that the original matching remains optimal is \(e^{-aT}\), as the test is the intersection of \(X_{rj}\ge\theta_j\). On this event the full cost is \(C\). The optimal row set is uniform and independent of the full matching cost by permutation symmetry of the enlarged board and almost-sure uniqueness. Its probability of being the first \(k\) rows is \(\binom{k+a}{k}^{-1}\). Multiplying any nonnegative or integrable measurable test of the matching cost by this event proves (1), also with a general test in place of the exponential. The same reasoning applies to a bounded symmetric test of its \(k\) selected edge costs.

## Distribution and kernel

Taking \(z=0\) gives \(\mathbb E P^a=\binom{k+a}{k}^{-1}\) for every integer \(a\ge0\). These are the moments of the probability density \(k(1-p)^{k-1}\) on \(0<p<1\), so equality follows by polynomial approximation on \([0,1]\). This gives (2).

For surplus indices \(a_i\ge0\) and complex marks \(z_i\) such that the displayed vectors lie in \(L^2\), the matrix
\[
 K_{ij}=\frac{F_{a_i+a_j}(z_i+\bar z_j)}
                    {\binom{k+a_i+a_j}{k}}
       =\mathbb E\!\left[(P^{a_i}e^{z_i C})
               \overline{(P^{a_j}e^{z_j C})}\right] \tag{4}
\]
is positive semidefinite. This is the row-addition Gram for all central and outer surplus indices. At a common real mark \(x\) and distinct \(a_i\) it is positive definite wherever finite, because \(P\) has full support in \((0,1)\) and \(e^{xC}\) is strictly positive. It also gives all alternating finite-difference inequalities of \(F_a(x)/\binom{k+a}{k}\) in \(a\), since the differences insert powers of \(1-P\). For the actual radius \(R_a=(k+a)n/k\), (1) gives
\[
 \frac{F_a(R_a u)}{\binom{k+a}{k}}
 =\mathbb E\!\left[e^{nuC}\exp\{-a(T-(n/k)uC)\}\right]. \tag{5}
\]
By (3), the modulus of the factor raised to the surplus power is less than one almost surely for \(\Re u<1\). The phase in this single expectation is still substantive. Gram positivity bounds the modulus of off-diagonal entries from above and supplies no positive lower bound on the scalar in (5).

## A conditional first moment

Put \(h_s=\sum_{j=0}^{s-1}(n-j)^{-1}\), \(1\le s\le k\). The Coppersmith--Sorkin expectation formula and (1) give
\[
 \mathbb E[C e^{-aT}]=\mathbb E[e^{-aT}]
                 \sum_{s=1}^{k}\frac{h_s}{a+s}.
\]
For independent \(Z_s\sim{\rm Exp}(s)\), let \(T'=\sum_s Z_s\). Then
\(\mathbb E[e^{-aT'}]=\prod_{s=1}^ks/(a+s)\), and insertion of \(Z_s\) multiplies this expectation by \(1/(a+s)\). Uniqueness of finite measures from the integer moments of \(e^{-T}\) gives the conditional expectation identity
\[
 \mathbb E[C\mid T=t]=
 \mathbb E\!\left[\sum_s h_s Z_s\,\biggm|\,T'=t\right]. \tag{6}
\]
One obtains an explicit continuous version as follows. View \(Z_s\) as the gap with \(s\) survivors among \(k\) iid rate-one exponentials. Conditional on their maximum \(t>0\), the other \(k-1\) unordered observations are independent exponentials conditioned below \(t\). At time \(v<t\), the survivor count is therefore \(1+\operatorname{Bin}(k-1,(e^{-v}-e^{-t})/(1-e^{-t}))\). Integrating \(h_s\) over the occupied gaps gives
\[
 \mathbb E[C\mid T=t]=\int_0^t
  \mathbb E\, h_{\,1+\operatorname{Bin}(k-1,(e^{-v}-e^{-t})/(1-e^{-t}))}\,dv . \tag{7}
\]
It follows that the conditional mean increases strictly in \(t\). For \(k>1\), its ratio to \(t\) decreases strictly, from \(k^{-1}\sum_s h_s\) at zero to \(1/n\) at infinity. Indeed at \(v=yt\), \(0<y<1\), the binomial success parameter is the tail at \(y\) of a variable on \((0,1)\) with density proportional to \(e^{-tx}\). This tail strictly decreases in \(t\) by monotone likelihood ratio. At \(t=0\) integrate \(1+\operatorname{Bin}(k-1,1-y)\) over uniform \(y\) to obtain the uniform law on \(\{1,\ldots,k\}\); at infinity the count tends to one almost everywhere. For the monotonicity of the unnormalized mean, keep \(v\) fixed in (7): its success parameter increases with \(t>v\), and the integration interval strictly increases.

These identities apply to the full scalar cost and the actual matching weights. They do not establish the original all-rank zero-free disk. The physical mean formula and conjecture are in [Wästlund, arXiv:2602.07563](https://arxiv.org/abs/2602.07563).
