# Sparse missing pairs and the distribution of optimal changes

Use the fixed-core incidence model of MINIMUM-OPTIMIZERS.md. Let M be its minimum number of optimal residue assignments, k its number of rows and r≥1 its minimum survivor count. Let t be the number of missing edges in the associated k-vertex clique graph. HARD-CORE-MOMENTS.md identifies the objective with a shifted Gamma integral and credits the graph inequality of Sah, Sawhney, Stoner and Zhao.

## A uniform estimate at every bounded average degree

Write \(2t=ka+b\), \(0\le b<k\), and set
\[
 u=\frac{k-b}{a+1},\quad v=\frac b{a+2},\quad U=u+v,\quad Q=\lceil U\rceil,\quad
 A=(a+1)^u(a+2)^v,\quad z=r+U+1 .
\]
Fix an upper bound on a. Uniformly over all such t and all positive r, for k sufficiently large,
\[
 c\,A\frac{\Gamma(z)}{r!}\ \le M\ \le C_a\,A\frac{\Gamma(z)}{r!}\,z^{Q-U}.
\]
In particular this determines \(\log M\) with an error at most \((Q-U)\log z+O_a(1)\) on the upper side and an absolute constant on the lower side. The edge count may be arbitrary in this range. At fixed r, with \(\beta=U/k\),
\[
 \log M=\beta k\log k+(\beta\log\beta-\beta)k+\log A+O_{a,r}(\log k).
\]

For the lower bound the cited graph inequality and integer convexity bound every polynomial \(Z_F(\lambda)\), \(\lambda\ge0\), below by \((1+(a+1)\lambda)^u(1+(a+2)\lambda)^v\). On \(x\ge z/2\ge2\), its value at \(\lambda=x-1\) is at least \(A x^U e^{-4}\). Indeed each factor \(1-(1-1/s)/x\) costs at most \(2/x\) in its logarithm. A Gamma variable of shape z and scale 1 has mean and variance z, so the fraction of its mass above z/2 is at least \(1-4/z\). The negative-argument contribution of \(Z_F(x-1)\) on \(0\le x\le1\) has absolute value at most \(2^k/(r+1)!\). Relative to the displayed main term this is at most \(2^k/((r+1)\Gamma(r+U+1))\), which tends to zero uniformly since \(U\ge k/(a+2)\).

For the upper bound take Q balanced disjoint cliques. For real q≤k let \(T(q)=q L(k/q)\), where L linearly interpolates \({j\choose2}\) at positive integers. The function \(T(q)=jk-qj(j+1)/2\) on \(j\le k/q\le j+1\) is continuous decreasing. Also \(T(U)=t\). Thus the balanced Q cliques have \(T(Q)\le t\) edges and one can add the remaining edges. Their independence polynomial at positive activities can only decrease. In fact Q is the smallest possible independence number by Turán's theorem applied to the complementary graph.

Let \(A_Q\) be the product of the Q balanced clique sizes. The piecewise-linear interpolation of \(\log j\) in place of L gives \(\log A\) at U and \(\log A_Q\) at Q. On a size interval \([j,j+1]\) its derivative in q is \(\log j-j\log(1+1/j)\), bounded in absolute value by \(1+\log(a+2)\) here. Hence \(A_Q\ll_a A\). For \(x\ge1\), \(\prod_{i=1}^Q(1+s_i(x-1))\le A_Q x^Q\). Integrate and absorb the same negative-argument error. Finally \(\Gamma(z+Q-U)/\Gamma(z)\le z^{Q-U}\) is Jensen's inequality for the concave power of a Gamma variable.

## Factorial estimate at integer U

Integer U is equivalent to integer u and v, since \(v=k-(a+1)U\). The two-size candidate then has \(q=U\) components. More generally take any disjoint-clique graph with sizes \(s_1,\ldots,s_q\), put \(n=r+q\), and let \(A_0=\prod s_i,\ B=\sum_i(1-1/s_i)\). Its objective W satisfies
\[
 \left|\frac{r!\, W}{A_0\,n!}-e^{-B/n}\right|
 \le \frac{c_0^2 e^{c_0}}{2n},\qquad c_0=\max_i(1-1/s_i).
\]
Expand \(Z_F(x-1)=A_0\prod_i(x-c_i)\), \(c_i=1-1/s_i\). Its normalized Gamma integral is \(\sum_{j=0}^q(-1)^j e_j(c)/(n)_j\), with \((n)_j=n(n-1)\cdots(n-j+1)\). Pad the c-list with r zeros. The quantity \(j!e_j(c)/(n)_j\) is the mean product on an ordered j-sample without replacement. Independent sampling gives \((B/n)^j\). The absolute error is bounded by \(c_0^j {j\choose2}/n\) by coupling up to the first repetition. For \(j>n\) the coefficient is zero and the same bound dominates. Summing after division by \(j!\) proves the estimate. At integer U and bounded a the all-r additive estimate in HARD-CORE-MOMENTS.md also makes this an asymptotic formula for the sharp minimum M, with an additional normalized error at most \(2^{k+1}/((r+1)A_0 n!)\).

## Which blocks change in an optimal completion?

Consider the actual finite systems constructed from these missing-pair clique components in MINIMUM-OPTIMIZERS.md. Select an optimal residue assignment uniformly. Compare its row choices to the designated optimum. At most one row changes in each block of \(s_i\) rows. Let J be the set of blocks in which every row retains its choice, and put
\[
 w_i=1/s_i,\quad S=\sum_iw_i,\quad \lambda=S/n.
\]
For any fixed J its number of completions is exactly
\[
 A_0\Big(\prod_{i\in J}w_i\Big)D_r(q-|J|).
\]
For each touched block its changing row is conditionally uniform, independently across those blocks given J. Conditional on \(|J|=j\), the law of J agrees exactly with independent inclusion of block i with odds \(w_i/n\), conditioned on the same j. The exact optimal law of J is within \(80/n\) in total variation of the unconditioned independent law with probabilities \(1/(ns_i+1)\). The law of \(|J|\) is within \(75/n\) of Poisson\((S/n)\). These estimates are uniform in the individual clique sizes and in r.

To prove the total variation bounds, put \(H_j=e_j(w)/(n)_j\) and set \(H_j=0\) past q. As above,
\[
 |H_j-\lambda^j/j!|\le {j\choose2}/(n j!),\qquad H_j\le1/j!.
\]
Up to the fixed factor \(A_0 n!/r!\), the exact weight of size j is \(H_j T_j\) with \(T_j=D_r(q-j)r!/(n-j)!\) for \(j\le q\). This last factor is the chance that an injection misses its specified fixed points and lies in [0,1]. Inclusion–exclusion and the sampling comparison with \(q-j\) ones among \(n-j\) points give
\[
 \left|T_j-\exp(-(q-j)/(n-j))\right|\le e/(2(n-j)).
\]
For \(j\le n/2\) this differs from \(\exp(-q/n)\) in total by at most \((e+2j)/n\). For \(j>n/2\) bound the two unnormalized masses by \(1/j!\) each. Thus the sum of absolute discrepancies to \(\exp(-q/n)\lambda^j/j!\) is at most \((e^2+6.5e)/n\). The total ideal weight is \(\exp(-q/n+\lambda)\ge e^{-1}\). Normalization gives total variation at most \(75/n\). Independent inclusion with odds \(w_i/n\) has a sum within \(2/n\) of the same Poisson law by independent Bernoulli-to-Poisson coupling and the difference of the means, each costing at most \(1/n\). Combining the common conditional subset laws proves the \(80/n\) assertion.

These are exact and asymptotic statements about the minimizing graph problem and the specified fiber construction. A global primorial cover needs its own evidence before it can be identified with one of these constructions. The accompanying replay tests the Turán rounding at 85,399 edge counts and compares the exact rational probability laws on 2,394 finite block systems.

