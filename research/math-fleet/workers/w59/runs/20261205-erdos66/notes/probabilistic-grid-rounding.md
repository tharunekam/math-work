# Logarithmic row counts on prescribed rational grids

For a sequence $x_i\in[0,1]$, write $Q_x(n)=\sum_{i=0}^n x_i x_{n-i}$. The following two assertions concern rational membership weights.

1. For **every** prescribed sequence of positive integers $d_i\to\infty$, there is a single sequence $x_i\in\{0,1/d_i,\ldots,1\}$ with ordinary limit $Q_x(n)/\log n\to 2/\log 2$. This includes arbitrarily slow growth and nonmonotone sequences.
2. Put $K=10^7$ and $d_i=\lceil K\sqrt{\log(i+2)}\rceil$ at **every** index, including zero. There is one choice of $x_i$ on these grids such that for **every** $n\ge64$, writing $k=\lfloor\log_2(n+1)\rfloor$,

$$
  2k-2\lceil\sqrt{k}\rceil\ \le Q_x(n)\ \le 2k+2\lceil\sqrt{k}\rceil .
$$

The constant $K$ is a convenient explicit bound. Both conclusions are existence statements. The Boolean membership requirement in Erdős 66 remains open.

## The deterministic center and the random variables

Use the rational sequence $b_i$ with quadratic denominators from the [harmonic all-row construction](harmonic-fractional-all-rows.md). For $n\ge64$ it has

$$
  2\log_2(n+1)\le Q_b(n)<2\log_2(n+1)+2 .
$$

Write $\ell_i=\log(i+2)$, with natural logarithms throughout unless a base is indicated. The same construction gives

$$
 0\le b_i\le1,\qquad b_i\le3\sqrt{\ell_i/(i+1)}.
$$

Indeed $b_i\le\sqrt{2/\log 2}\,p_i$, $(i+1)p_i^2\le H_{i+1}\le1+\log(i+1)\le2\ell_i$, and $2/\log 2<3$.

Independently at each index, round $b_i$ to one of the two adjacent multiples of $1/d_i$. Round up with probability equal to the fractional part $\theta_i=\{d_i b_i\}$, and down otherwise. An integral grid coordinate is unchanged with probability one. These probabilities are rational. With $e_i=X_i-b_i$,

$$
 \mathbb E e_i=0,\quad |e_i|\le d_i^{-1},\quad
 \sigma_i^2=\mathbb E e_i^2=\theta_i(1-\theta_i)/d_i^2
       \le \min\{1/(4d_i^2), b_i/d_i\}.
$$


For a fixed $n$, the terms $2X_iX_j$ indexed by $i<j,\ i+j=n$, together with $X_{n/2}^2$ if $n$ is even, are independent. Their coordinate pairs are disjoint. Consequently

$$
 \mu_n=\mathbb E Q_X(n)=Q_b(n)+\mathbf1_{2\mid n}\,\sigma_{n/2}^2 ,
$$

where the extra term is read only on even rows. Different rows can be dependent.

We use the following form of Bernstein's inequality. Independent centered summands of absolute value at most $M$, with total variance $V$, satisfy

$$
 \Pr(|S|\ge t)\le2\exp\!\left({-t^2\over 2(V+Mt/3)}\right).
$$

For $0\le\lambda M<3$, Taylor expansion and $h!\ge2\cdot3^{h-2}$ for $h\ge2$ give $\mathbb E\exp(\lambda Y)\le\exp(\lambda^2\mathbb E Y^2/[2(1-\lambda M/3)])$ for each summand $Y$. Multiply the bounds, apply Markov's inequality with $\lambda=t/(V+Mt/3)$, and apply the same argument to the opposite tail. The case $V=0$ is deterministic.

## Arbitrarily slowly diverging denominators

Suppose $d_i\to\infty$. Every outcome satisfies $X_i\le b_i+1/d_i$. Thus

$$
 M_n=2\sup_{i\ge\lceil n/2\rceil}(b_i+1/d_i)\longrightarrow0.
$$

Each nonnegative unordered row summand lies in $[0,M_n]$, since at least one index is at least $n/2$ and every weight is at most one. Its variance is at most $M_n$ times its mean. Hence the sum of variances is $V_n\le M_n\mu_n=o(\log n)$. The centered summands also have absolute value at most $M_n$.

For each fixed $\varepsilon>0$, Bernstein's bound at $t=\varepsilon\log n$ is eventually at most $2n^{-3}$, because $V_n+M_nt/3=o(\log n)$. Borel–Cantelli gives $|Q_X(n)-\mu_n|\le\varepsilon\log n$ eventually almost surely. Intersecting these events for $\varepsilon=1,1/2,1/3,\ldots$ and using $\mu_n/\log n\to2/\log2$ proves the first assertion.

## A single square-root-log grid on all registered rows

Take $d_i=\lceil K\sqrt{\ell_i}\rceil$ with $K\ge1$. All estimates below hold for $n\ge64$ and include the initial coefficients. We have

$$
 \sigma_i^2\le 3/(K\sqrt{i+1}).
$$

For $i<j$, $i+j=n$, the centered product is $b_i e_j+b_j e_i+e_i e_j$. Here $\ell_j\ge\ell_n/2$, $j+1\ge(n+1)/2$, $|e_i|\le2/K$, and $b_j\le5\sqrt{\ell_n/(n+1)}$. The elementary bound $\ell_n\le\sqrt{n+1}$ follows by comparing values and derivatives of the two functions for real $n\ge0$. These estimates bound the absolute value of the **doubled** centered product by $32/(K\sqrt{\ell_n})$. For an even row the diagonal square has oscillation at most $2/d_{n/2}$, since its possible inputs in $[0,1]$ are separated by at most $1/d_{n/2}$. Its centered absolute value satisfies the same bound.

Independence and centering make the three product terms pairwise uncorrelated. Thus, before doubling,

$$
 \operatorname{Var}(X_iX_j)
   =b_i^2\sigma_j^2+b_j^2\sigma_i^2+\sigma_i^2\sigma_j^2.
$$

The sums below run over $i<j$, $i+j=n$.

- The first sum is at most $54\sqrt2\,\ell_n^2/(K\sqrt{n+1})\le2000/K$. Use $\sum_{i\le n/2}\ell_i/(i+1)\le\ell_n(1+\log(n+1))\le2\ell_n^2$. Also $\log x\le4x^{1/4}$ for $x\ge1$, giving $\ell_n^2/\sqrt{n+1}\le24$.
- The second sum is at most $108\ell_n/(K\sqrt{n+1})\le108/K$, using $b_j^2\le18\ell_n/(n+1)$ and $\sum_{i=0}^n(i+1)^{-1/2}\le2\sqrt{n+1}$.
- The third sum is at most $36/K^2$. The bound $\sum_{i=0}^n[(i+1)(n-i+1)]^{-1/2}\le4$ follows by splitting at the midpoint and using the same inverse-square-root sum on each half.

Doubling each off-diagonal product multiplies its variance by four. The diagonal contributes at most $4/d_{n/2}^2\le8/K^2$. We may therefore use $V=10000/K$ and $M=32/(K\sqrt{\ell_n})$ uniformly.

The deterministic row $Q_b(n)$ has distance at least $\sqrt k/2$ from both envelope boundaries. Indeed $2k\le Q_b(n)<2k+4$ and $2\lceil\sqrt k\rceil-4\ge\sqrt k/2$ for $k\ge6$. Set $t=\sqrt k/4$. The even-row mean correction is at most $1/4\le t$, so $|Q_X(n)-\mu_n|\le t$ suffices.

For $n\ge64$, $\ell_n/2\le k\le2\ell_n$. The upper bound follows from $\log2\ge1/2$. For the lower bound, $n+2\le2^{k+1}$ since $n+1$ is an integer strictly below $2^{k+1}$. Hence $Mt\le12/K$ and

$$
 {t^2\over 2(V+Mt/3)}\ \ge\ {K\ell_n\over672000}.
$$

Our stated $K=10^7$ makes each row's failure probability at most $2(n+2)^{-3}$. Summing these probabilities over every $n\ge64$ gives a number strictly less than one. A common outcome therefore satisfies every registered row.
