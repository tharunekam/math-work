# Independent grid rounding below the square-root logarithmic scale

Let $b_i$ be the deterministic rational weights with quadratic denominators in [the harmonic construction](harmonic-fractional-all-rows.md). Fix any positive integer grid sizes $d_i$ satisfying $d_i=o(\sqrt{\log(i+2)})$. Independently round each $b_i$ to its adjacent multiples of $1/d_i$, with probabilities giving mean $b_i$. Write
$$
R_n=\sum_{i+j=n}X_iX_j,\qquad m_n=\mathbb E R_n.
$$
Almost surely, for every fixed $C>0$ and every $\varepsilon>0$, every sufficiently large dyadic interval $[N,2N)$ contains at least $N^{1-\varepsilon}$ rows with $R_n\le m_n-C\sqrt{\log N}$. In particular the probability of satisfying the dyadic envelope eventually is zero for this rounding procedure. [The companion upper result](probabilistic-grid-rounding.md) gives positive probability of satisfying every required row when $d_i=\lceil K\sqrt{\log(i+2)}\rceil$ for a sufficiently large absolute $K$. These statements about independent rounding leave dependent and deterministic choices open.

## Quantitative deficit

Set $D_N=\max\{d_i:N/3\le i\le4N/3\}$, with the maxima taken over integers. It suffices to prove that for each $0<\varepsilon<1/4$, there is $c_\varepsilon>0$ for which every sufficiently large dyadic interval almost surely has at least $N^{1-\varepsilon}$ rows with deficit at least $c_\varepsilon\log N/D_N$. Since $D_N=o(\sqrt{\log N})$, this implies the stated result by taking a countable intersection over rational tolerances.

The harmonic weights satisfy
$$
\tfrac14\sqrt{H_{i+1}/(i+1)}\le p_i\le\sqrt{H_{i+1}/(i+1)} .
$$
For the lower bound use $H_{2i+1}=Q_p(2i)\le2p_i\sum_{j=0}^ip_j$ by symmetry and monotonicity, together with $\sum_{j=0}^ip_j\le2\sqrt{(i+1)H_{i+1}}$. Clipping affects only the first three indices, and rationalization changes coordinate $i$ by at most $1/[16(i+1)(i+2)]$. Consequently $b_i$ is bounded above and below by positive constant multiples of $\sqrt{\log(i+2)/(i+1)}$ for all sufficiently large $i$. Also $m_n=Q_b(n)+[2\mid n]\operatorname{Var}(X_{n/2})=2\log_2(n+1)+O(1)$.

Fix $N\le n<2N$ and its bulk off-diagonal pairs $i<j$, $i+j=n$, $n/3\le i,j\le2n/3$. There are order $n$ such pairs, each with $b_i b_j$ of order $\log n/n$. Their total contribution to $m_n$ is therefore at least $a\log N$ for one absolute $a>0$. At these indices $d_i b_i=o(1)$ uniformly. Each pair contribution equals $2/(d_i d_j)$ times a Bernoulli variable of parameter $p_{ij}=d_i d_j b_i b_j\le1/2$ for sufficiently large $N$. All the off-diagonal terms of this row and its possible diagonal term are independent, because their underlying coordinate sets are disjoint.

## One-row probability from a change of measure

Choose a small constant $0<\delta<1/2$ and set $\eta=\delta/D_N$. In the product law for the terms of this one row, replace the bulk success probabilities by $(1-\eta)p_{ij}$. Keep all other terms at their original laws. The tilted mean decreases by at least $a\delta\log N/D_N$. Each independent summand belongs to $[0,2]$, so the tilted variance is bounded by twice the tilted mean, hence by $O(\log N)$ uniformly in the shell. The mean shift divided by $\sqrt{\log N}$ tends to infinity. Chebyshev's inequality then shows that
$$
 E_n=\{R_n\le m_n-a\delta\log N/(2D_N)-1\}
$$
has tilted probability at least $3/4$ for all sufficiently large $N$.

For one Bernoulli coordinate the relative entropy of the tilted law with respect to the original is at most its chi-squared divergence $\eta^2p_{ij}/(1-p_{ij})\le2\eta^2 p_{ij}$. Relative entropies add over independent terms. Since $\sum p_{ij}\le D_N^2\sum b_i b_j=O(D_N^2\log N)$, the total relative entropy is $O(\delta^2\log N)$ with an absolute implied constant. If an event has tilted probability $v$ and original probability $u$, grouping the two laws according to the event gives an entropy lower bound $v\log(1/u)-\log2$. Choosing $\delta$ sufficiently small in terms of $\varepsilon$, the original probability of $E_n$ is at least $N^{-\varepsilon/2}$ uniformly throughout the shell.

## Concentration of the number of bad rows

Set $L_n=m_n-a\delta\log N/(2D_N)$ and let $T_n=\max(0,\min(1,L_n-R_n))$. Thus $\mathbb E T_n\ge\mathbb P(E_n)$, and $T_n$ vanishes unless the desired deficit occurs. Both $-T_n$ and $R_n+T_n$ are increasing functions of the underlying independent coordinates. Harris's inequality applied to these pairs and the decomposition $R_n=(-T_n)+(R_n+T_n)$ gives
$$
 0\le\operatorname{Cov}(T_n,T_m)\le\operatorname{Cov}(R_n,R_m).
$$

For completeness, positive association here follows by induction on the finitely many independent coordinates. For one coordinate $Z$ and an independent copy $Z'$, twice the covariance of two increasing functions is the expectation of $(f(Z)-f(Z'))(g(Z)-g(Z'))\ge0$. Condition on the last coordinate and apply the law of total covariance for the induction step.

Write $S=\sum_{i\le2N}b_i=O(\sqrt{N\log N})$. Two distinct off-diagonal products sharing only $i$ have covariance $\operatorname{Var}(X_i)b_jb_k\le b_i b_j b_k$. Their summed contribution for a fixed pair $\{i,j\}$ is $O(b_i b_j S)$. Its own variance is at most $b_i b_j$, and its covariance with either endpoint's squared diagonal term is at most $b_i b_j$, because $0\le X_i\le1$. For a fixed diagonal term the analogous total is at most $O(b_i(1+S))$. Disjoint products are independent. The factors two for ordered off-diagonal pairs are absolute constants. As $Q_b(n)=O(\log N)$, the sum of these covariance bounds over the entire shell is $O(N^{3/2}(\log N)^{3/2})$.

It follows that $T=\sum_{N\le n<2N} T_n$ has mean at least $N^{1-\varepsilon/2}$ and variance at most the preceding bound. Chebyshev gives $\mathbb P(T<\mathbb ET/2)=O(N^{-1/2+\varepsilon}(\log N)^{3/2})$. These bounds are summable on dyadic $N$. Borel–Cantelli now gives at least $N^{1-\varepsilon}$ such rows on every sufficiently large dyadic shell, proving the quantitative assertion.
