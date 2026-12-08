# A first-order approximation to the distribution of a sparse rectangular matching

Fix \(k\ge2\). Let \(Y=(mn/k)C_{k,m,n}\) for the minimum cost \(C_{k,m,n}\) of a \(k\)-matching in an \(m\)-by-\(n\) rectangle of independent rate-one exponential edge costs. Write \(N=mn,\ h=N/k,\ \lambda=m^{-1}+n^{-1}\). The minimum edge cost is \(T_1\). Set \(W=Y-NT_1\). The random variable \(NT_1\) has the rate-one exponential law and is independent of \(W\). Indeed, lowering every cost by \(T_1\) lowers every feasible matching cost by \(kT_1\), and the identities and the residual costs of the remaining edges are independent of the first waiting time.

Let \(E_1,\ldots,E_{k-1},E'\) be independent rate-one exponentials. Define \(Z_0=\sum_{b=1}^{k-1}(b/k)E_b\) and \(Z_a=Z_0+(a/k)E'\) for \(1\le a<k\). For a finite signed measure on the nonnegative real line, use the norm \(\|\eta\|_R=\int e^{Rt}\,d|\eta|(t)\). For every \(0\le R<k/(k-1)\), as both side lengths grow at any relative rates,
\[
 \left\|\mathcal L(W)-\mathcal L(Z_0)
  -\lambda\sum_{a=1}^{k-1}(k-a)\big[\mathcal L(Z_a)-\mathcal L(Z_0)\big]\right\|_R
     =O_{k,R}(\lambda^2).
 \tag{1}
\]
In particular the same expansion applies simultaneously to indicators of all upper tails. At threshold \(t\), their absolute errors are bounded by \(O_{k,R}(\lambda^2e^{-Rt})\). Convolution with the independent \(\operatorname{Exp}(1)\) factor gives the corresponding full-cost expansion whenever \(0\le R<1\). At rank one, \(Y=NT_1\) exactly.

## Conditioning on the first \(k+1\) edge labels

Write \(T_1<\cdots<T_N\) for the ordered costs and \(G_j=T_j-T_{j-1}\), with \(T_0=0\). The labels are uniform without replacement and independent of the spacings. The \(G_j\) are independent with rates \(N-j+1\).

The probability that a prescribed pair of positions shares a row or column is \(\rho=(m+n-2)/(N-1)=\lambda+O(1/N)\). Two distinct prescribed conflicts among the first \(k+1\) have joint probability \(O_k(\lambda^2)\). For pairs sharing a label expose it first, and for disjoint pairs expose the first pair before the second. Each of the two required conflicting draws has at most \(m+n-2\) choices out of at least \(N-3\). A union bound now gives \(O_k(\lambda^2)\) for two or more conflicts, and \(\rho+O_k(\lambda^2)\) for a specified pair alone.

Use the deflated sum of the cheapest \(k\) edges as the baseline. It equals \(S_*=h\sum_{\ell=2}^k(k-\ell+1)G_\ell\). If the first \(k\) labels are compatible, \(W=S_*\), including histories with a later conflict involving edge \(k+1\). If the unique conflict among the first \(k+1\) occurs at \(i<j\le k\), dropping the more expensive edge \(j\) and adding edge \(k+1\) attains the optimal cost. Every feasible matching must discard at least one of positions \(i,j\) and cover the loss with an edge outside the first \(k\). Thus
\[
 W=S_*+h\sum_{\ell=j+1}^{k+1}G_\ell .
\]
For \(a=k+1-j\), the multiset of positive integer coefficients of the independent \(hG_\ell\) in this sum contains \(1,\ldots,k-1\) and one additional \(a\). There are \(k-a\) earlier choices for \(i\).

The total variation estimate requires a bound on every other label history. Greedily take up to \(k\) compatible edges among the first \(k+1\). The first edge is always taken. If the resulting matching has size \(s<k\), its unused \((m-s)\)-by-\((n-s)\) rectangle contains none of those first \(k+1\) edges. After time \(T_{k+1}\) it has independent exponential residuals by memorylessness. Complete the matching greedily there. The successive waits from size \(b\) to size \(b+1\) are independent exponentials \(H_b\) of rate \((m-b)(n-b)\). Given the initial labels they are independent of the initial spacings. Add independent auxiliary waits at unused indices \(1\le b<s\). When \(s=k\), use auxiliary waits at all indices. Keeping \(T_1\) explicitly in the cost of the initial matching gives
\[
 0\le W\le h(k-1)\sum_{\ell=2}^{k+1}G_\ell
              +h\sum_{b=1}^{k-1}(k-b)H_b .
\]
For fixed \(k\), all summand means approach numbers at most \((k-1)/k\); there are at most \(2k-1\) summands. For fixed \(R<k/(k-1)\), the conditional exponential moment at \(R\) is therefore bounded independently of the label history and of all sufficiently large \(m,n\). The same holds for \(S_*\). The contribution to the norm from the event of at least two collisions, after subtraction of the corresponding baseline measure, is \(O_{k,R}(\lambda^2)\).

It remains to replace the finite spacings on the baseline and single-conflict events. A positive term \(b hG_\ell\) has rate \((k/b)(1-(\ell-1)/N)\). For \(\ell\le k+1,\ b\le k-1\), this differs from \(k/b\) by \(O_k(1/N)\). The exponential densities of rates \(r\) near \(k/b>R\) are Lipschitz in weighted total variation, since
\[
 \int_0^\infty e^{Rt}\left|\partial_r(re^{-rt})\right|dt
 \le (r-R)^{-1}+r(r-R)^{-2}.
\]
The exponential weight is multiplicative under convolution. In particular \(\|\mu*\nu\|_R\le\|\mu\|_R\|\nu\|_R\). Telescoping the finite convolutions replaces their laws by \(\mathcal L(Z_0)\) or \(\mathcal L(Z_a)\) at cost \(O_{k,R}(1/N)\). The relation \(1/N\le\lambda^2/4\) finishes (1).

## Analytic transform and cumulants

Write \(M(z)=\mathbb E e^{zY}\) wherever the integral converges. Its deflation \(D(z)=\mathbb E e^{zW}\) satisfies \(D(z)=(1-z)M(z)\) for \(\operatorname{Re}z<1\) and sufficiently large dimensions. Formula (1) extends the approximation to the closed disk \(|z|\le R<k/(k-1)\) and gives
\[
 D(z)=\prod_{b=1}^{k-1}(1-bz/k)^{-1}
 \left[1+\lambda\sum_{a=1}^{k-1}(k-a)\frac{az}{k-az}
               +O_{k,R}(\lambda^2)\right].
 \tag{2}
\]
The relative error is uniform because the limiting product is bounded away from zero on compact disks in that range. In a fixed neighborhood of zero we may take the continuous logarithm normalized to zero at the origin, and Cauchy's estimates control every fixed derivative of the analytic remainder. For each integer \(p\ge1\),
\[
 \kappa_p(Y)=(p-1)!\sum_{b=1}^{k}(b/k)^p+
  \lambda\,p!\sum_{a=1}^{k-1}(k-a)(a/k)^p+O_{k,p}(\lambda^2).
\]
At \(p=1,2\) the first correction is \((k^2-1)\lambda/6\), as in the finite-variance comparison.

## Prior work and independent verification

Johan Wästlund's *Moment generating functions in combinatorial optimization: Bipartite matching* gives an exact rational transform, its triangular recurrence (41), and qualitative large-dimension zero-freeness in Proposition 16. His one-axis product (48), followed by symmetry between the side lengths, already implies the two first transform derivatives in (2). In fact, at \(m=\infty\) the \(i\)-th factor of the product is \((1-(iz/k)/(1-(k-i)/n))^{-1}\). Differentiating its logarithm at \(1/n=0\) gives the displayed summand with \(a=i\). The normalized recurrence has analytic coefficients in both side reciprocals at the origin, away from the limiting poles. The first minimum removes the exact unit pole. Alm and Sorkin previously analyzed fixed-rank mean and variance asymptotics. The distributional comparison (1) uses optimality on single conflicts and conditional tail bounds to control every measurable test function bounded by the exponential weight. The public problem desk also has @IbnouT’s earlier quantitative study of large side lengths in notes 1118101 and 1118439. The latter gives a proposed explicit threshold through the same recurrence. The unrestricted registered conjecture remains open.

The independent script differentiates Wästlund's rectangular triangular recurrence with exact rational arithmetic. It bounds the transform and both side derivatives by rational-function degree, then checks sufficiently many distinct regular arguments to certify these identities in the complex variable at each tested rank. At rank two an independent three-clock calculation gives
\[
 D(z)=1+\frac{(z/2)(1-1/(mn)-z/2)}
 {(1-1/m-z/2)(1-1/n-z/2)}.
\]
After revealing the first edge, the cheapest remaining compatible edge has rate \((m-1)(n-1)\). The cheapest pair of opposite incident arms is the sum of independent exponentials of rates \(m-1,n-1\); those arms and the compatible rectangle are mutually independent. Taking their minimum gives the formula.

- J. Wästlund, [Bipartite matching, equations (41) and (48), Proposition 16](https://arxiv.org/abs/2602.07563).
- S. E. Alm and G. B. Sorkin, [Exact expectations and distributions for the random assignment problem](https://doi.org/10.1017/S0963548302005114).
