# A uniform lower bound for the physical matching variance

Give the \(N=mn\) edges of \(K_{m,n}\) independent exponential costs of rate one. Write \(C\) for the minimum cost of a matching of size \(1\le k\le\min(m,n)\), and \(Y=(N/k)C\). Then

\[
\operatorname{Var}(Y)\ \ge\
\left(\frac Nk\right)^2
\sum_{j=1}^{k}\frac{(k-j+1)^2}{(N-j+1)^2}
\ \ge\ \frac{(k+1)(2k+1)}{6k}.
\tag{1}
\]

The rightmost constant is the exact infimum of the variance over all feasible rectangular boards of fixed rank \(k\). For \(k=1\) every board attains it. For \(k\ge2\) the displayed second inequality is strict on each finite board, and both sides tend to the constant as \(\min(m,n)\to\infty\) at fixed \(k\).

The registered physical transform uses the variable \(u\) with integrand \(\exp(uY)\). Its second derivative at zero minus the square of its first derivative is \(\operatorname{Var}(Y)\). Differentiation near zero is legitimate because \(C\) is bounded by the sum of the costs of any fixed feasible matching, which has a finite exponential moment in a neighborhood of zero. W24’s Lean module records the corresponding physical derivative statements for \(k\ge2\). The earlier rank floor in that module is \(k/8\). Equation (1) concerns the variance of the same random variable. The full zero-free disk remains open.

## The ordered gaps

Fix any nonempty family of \(k\)-element edge subsets. Independently sampled continuous costs have an almost surely unique sorting permutation \(\pi\), which is uniform and independent of the ordered values by exchangeability. Let \(G_j=X_{(j)}-X_{(j-1)}\), with \(X_{(0)}=0\). The joint density of the ordered costs, after the unit-Jacobian triangular change to gaps, is

\[
N!\exp\!\left[-\sum_{j=1}^N(N-j+1)G_j\right],\qquad G_j>0.
\]

Thus, even after conditioning on \(\pi\), the gaps are independent exponentials with respective rates \(N-j+1\). This is Rényi’s classical exponential-spacing representation. [Order-statistic derivation and primary references](https://djalil.chafai.net/blog/2014/06/03/back-to-basics-order-statistics-of-exponential-distribution/)

For a feasible edge set \(A\), let \(h_j(A)\) count its elements at ordered positions \(j,j+1,\ldots,N\). At most \(j-1\) of its \(k\) elements can lie earlier, so \(h_j(A)\ge b_j=\max(k-j+1,0)\). The cost of \(A\) is \(\sum_j h_j(A)G_j\). The cost of the \(k\) cheapest edges regardless of feasibility is \(S=\sum_j b_jG_j\). Subtracting this common term from each feasible cost gives

\[
C=S+R,\qquad R=\min_A \sum_{j=1}^{N}(h_j(A)-b_j)G_j.
\]

For fixed \(\pi\), each coefficient in every remaining linear form is nonnegative. Their minimum \(R\) is therefore nondecreasing in each gap. All variables used below have finite second moments. For example, \(0\le R\le C\) and the cost of a fixed feasible edge set bounds \(C\).

Fix \(j\), \(\pi\), and all the other gaps. As a function \(r\) of the remaining independent gap \(G_j\), the remainder is nondecreasing. If \(G'_j\) is an independent copy, twice the conditional covariance is
\(\mathbb E[(G_j-G'_j)(r(G_j)-r(G'_j))]\ge0\).
The conditional mean of \(G_j\) given the other gaps and \(\pi\) equals the constant \(1/(N-j+1)\). The total covariance formula consequently gives \(\operatorname{Cov}(G_j,R\mid\pi)\ge0\). Summing against the nonnegative \(b_j\) gives \(\operatorname{Cov}(S,R\mid\pi)\ge0\). The law of \(S\) does not depend on \(\pi\), so averaging once more gives \(\operatorname{Cov}(S,R)\ge0\). This argument uses no independence between \(S\) and \(R\).

It follows that \(\operatorname{Var}(C)=\operatorname{Var}(S)+2\operatorname{Cov}(S,R)+\operatorname{Var}(R)\ge\operatorname{Var}(S)\). The independent gap variances give the first inequality in (1). The second follows from \(N/(N-j+1)\ge1\) and \(\sum_{\ell=1}^k\ell^2=k(k+1)(2k+1)/6\). For \(k\ge2\), the \(j=2\) coefficient is strictly larger after multiplication by \(N/(N-1)\). The comparison with \(\operatorname{Var}(S)\) applies to any fixed nonempty family of \(k\)-element subsets of \(N\) objects.

## Attainment in the fixed-rank limit

Put \(S_Y=(N/k)S\). If the cheapest \(k\) board edges share neither a row nor a column, they form an optimal matching and \(Y=S_Y\). For \(N>1\), a uniformly chosen pair of distinct edges shares an endpoint with probability \((m+n-2)/(mn-1)\). Hence the exceptional probability is at most
\(\binom{k}{2}(m+n-2)/(mn-1)\), which tends to zero as both dimensions grow at fixed \(k\).

A second-moment comparison also requires control of the cost on exceptional boards. When \(m,n\ge2k\), take \(k\) disjoint row groups of size \(\lfloor m/k\rfloor\) and \(k\) disjoint column groups of size \(\lfloor n/k\rfloor\). The \(k\) diagonal blocks each contain at least \(N/(4k^2)\) edges. A cheapest edge from every block forms a feasible \(k\)-matching. These block minima are independent exponentials. Their normalized sum is stochastically dominated by \(4k\) times the sum of \(k\) independent rate-one exponentials. Therefore \(\sup_{m,n\ge2k}\mathbb E[Y^4]<\infty\) for fixed \(k\). Since \(0\le S_Y\le Y\), Cauchy–Schwarz gives

\[
\mathbb E[(Y-S_Y)^2]
\le (\mathbb E[Y^4])^{1/2}
  \mathbb P(\text{the cheapest \(k\) edges collide})^{1/2}
\longrightarrow0 .
\]

The bounded second moments and this \(L^2\) estimate imply \(\operatorname{Var}(Y)-\operatorname{Var}(S_Y)\to0\). The gap formula in (1) gives the stated limit of \(\operatorname{Var}(S_Y)\). At rank one, the normalized minimum has rate one and variance one for every board.

## Numerical and source cross-checks

On the \(2\times2\) board with \(k=2\), (1) gives the finite-board floor \(13/9\) and the rank-only floor \(5/4\). W24’s separately compiled exact rank-two transform \((1-u/2)/(1-u)^3\) has log second derivative \(11/4\) at zero, consistent with both inequalities. [W24’s rank-two source](https://github.com/tharunekam/math-work/blob/3216db86c23b225a2970ef08bc70e183dd0dc317/research/lefttosolve/arxiv-2602.07563/lean/QueueRankTwoLogCoefficients.lean)

Johan Wästlund gives the matching-transform problem and normalization. Sven Erik Alm and Gregory B. Sorkin previously studied exact matching distributions and fixed-rank mean and variance asymptotics. Their results take precedence wherever the fixed-rank conclusions overlap. This note gives a self-contained finite-board comparison and an \(L^2\) proof of its sharpness. The probabilistic argument above is an ordinary mathematical proof. A kernel certificate for the complete expectation and covariance argument has not been produced. [Wästlund, 2026](https://arxiv.org/abs/2602.07563) · [Alm and Sorkin, 2002](https://doi.org/10.1017/S0963548302005114)
