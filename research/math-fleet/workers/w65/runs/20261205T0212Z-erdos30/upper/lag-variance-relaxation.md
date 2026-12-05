# Ordered differences with simultaneous lag variance tests

Use the notation and full linear injection hull of [the first note](order-difference-relaxation.md). The following model retains single-ruler additivity in each sample and all linear injection bounds in each sample. It also satisfies in expectation the variance inequality of distinct integers for every subset of every fixed lag.

Let $K\ge3$, $A=\lceil K/\sqrt{24}\rceil$ and

$$
B_K=\max_{1\le h<K}\left(R_h+\frac{2A s_h}{T_h}\right),\qquad
\lambda=\lceil B_K\rceil,\qquad N=\lambda(K-1)+2A .
$$

Take independent symmetric random variables $X_0,\dots,X_{K-1}$ with values $\pm A$. The marks $a_i=\lambda i+A+X_i$ are ordered integers in $[0,N]$. Indeed $B_K\ge R_1+2A=K/2+2A$.

**Linear tests in each realization.** Every entry of the difference vector differs from its affine value $\lambda d$ by at most $2A$. Consequently the sum of any $s$ entries is at least the sum of the smallest $s$ affine values minus $2As$. Checking rank-block endpoints again suffices, because the lower bound is piecewise affine and $s(s+1)/2$ is convex. At the endpoint $s_h$ this reads $\lambda T_h-2A s_h\ge s_h(s_h+1)/2$, precisely the condition defining $B_K$. The complementary label $N+1-D_{i,d}$ is at least $1+\lambda(K-1-d)$, so all upper tests follow by the rank argument in the first note.

**Variance tests.** Fix a lag $d$ and any nonempty subset $S$ of its starting indices, of cardinality $r$. Let $D_i=a_{i+d}-a_i$ and let $\bar D_S$ be the sample mean over $S$. Each centered noise $Z_i=X_{i+d}-X_i$ has variance $2A^2$. For $i\ne j$ the covariance is $-A^2$ if $|i-j|=d$, and zero otherwise. Thus

$$
\mathbb E\sum_{i\in S}(D_i-\bar D_S)^2
=2rA^2-\frac1r\operatorname{Var}\left(\sum_{i\in S}Z_i\right)
\ge2(r-1)A^2\ge\frac{r(r^2-1)}{12}.
$$

The last inequality uses $r(r+1)\le K(K-1)\le24A^2$. A version centered at any deterministic value follows by adding the square of the offset of the sample mean on both sides. All nonnegative superpositions of these tests, including those restricted to local index windows, hold simultaneously in expectation.

**Diameter.** For every $h$,

$$
\frac{2As_h}{T_h}=\frac{4A}{h+1}+
\frac{2A(h-1)}{(h+1)(3K-2h-1)}.
$$

The second term is $O(1)$ uniformly. Put $K'=K-4A=(1-\sqrt{2/3})K+O(1)$. The exact expression in the first note for $K-R_h$ shows that

$$
K-R_h-\frac{2A s_h}{T_h}\ \ge\ \frac{K'}{h+1}+\frac h4-O(1).
$$

Taking $h+1$ nearest $\sqrt{3K'}$ bounds the minimum by $O(\sqrt K)$. As $K'$ is a fixed positive proportion of $K$ for large $K$, any minimizing $h$ has $h\asymp\sqrt K$. On those indices the exact expression simplifies uniformly to $K'/(h+1)+(h+1)/3+O(1)$. The arithmetic-geometric mean inequality and the same trial index give

$$
B_K=K-2\sqrt{(1-\sqrt{2/3})K/3}+O(1),\qquad
K=\sqrt N+\left(\sqrt{\frac{1-\sqrt{2/3}}3}+o(1)\right)N^{1/4}.
$$

The variance tests hold in expectation, so a nonlinear proof that uses them pointwise and branches on their values can escape this model. Joint variance tests among entries of different lags remain additional constraints as well. These qualifications are necessary for the obstruction proved here.
