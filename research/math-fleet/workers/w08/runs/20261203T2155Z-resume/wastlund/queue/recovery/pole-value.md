# An all-size endpoint product

Set $u=kt/(mn)$ and write $P(u)=Q(u)F(mnu/k)$ with all factors in the denominator of Wästlund's Proposition 9 normalized to constant term one. Set
\[
\alpha_{ij}=\frac{mn(i-j)}{k(m-j)(n-k+i)},\qquad 0\le j<i\le k.
\]
Here $j$ counts deaths. Then, for all $1\le k\le m,n$,
\[
\boxed{P(1)=\frac{k!}{k^k}\prod_{1\le j<i<k}(1-\alpha_{ij}).}
\]

The holding-path formula gives $P(u)=\sum_\pi w_\pi\prod_{(i,j)\notin\pi}(1-\alpha_{ij}u)$, with positive probabilities $w_\pi$. Since $\alpha_{k0}=1$, a contribution at $u=1$ can survive only if the path visits $(k,0)$. Such a path makes every birth before its first death, an event of probability $(m)_k/m^k$ with the falling factorial. The states $(i,0)$ are visited on every such path, and all states $1\le j<i<k$ are missed. At the final stage the remaining discrepancy is a one-dimensional sum. A path taking $r<k$ deaths before the terminal stage clock has conditional probability
\[
\frac{(k)_r}{(m)_r}\frac{m-k}{m-r}.
\]
For $r=k$ its probability is $(k)_k/(m)_k$. Given $r<k$, the missed final factors have indices $j=r+1,\ldots,k-1$, each with
\[
1-\alpha_{kj}=\frac{j(m-k)}{k(m-j)}.
\]
Clearing $(m)_k$ in the conditional weighted sum gives term $k!\binom{k}{r}((m-k)/k)^{k-r}$ for each $r$, including $r=k$. Hence the conditional sum equals $k!(m/k)^k/(m)_k$. Multiplication by the no-death probability proves the identity. For $m=k$ all $k$ final deaths occur and the same computation reduces to its $r=k$ term. For $k=1$ the empty product gives one. Each interior factor is strictly positive because
\[
k(m-j)(n-k+i)(1-\alpha_{ij})
=(k-i)\{m(n-k)+kj\}+j(m-k)n>0
\]
when $1\le j<i<k$.

**Square specialization and first variation.** For $m=n=k$, put $a=k-i$ and $b=j$. At an interior holding state,
\[
1-\alpha_{ij}=\frac{ab}{(k-a)(k-b)}.
\]
Consequently
\[
P(1)=\frac{k!}{k^k}\prod_{i=2}^{k-1}
\left(\frac{(i-1)!}{i^{i-1}}\right)^2.
\]
For $k\ge2$ the first derivative is
\[
-\frac{P'(1)}{P(1)}
=(k-1)^2+\sum_{1\le j<i<k}\frac{\alpha_{ij}}{1-\alpha_{ij}}.
\]
For a proof, include any zero-cost state with $i=j<k$ among the trajectory's visits, with mark zero. Every complete square trajectory then has $2k-1$ holding events. All unit marks form the no-death and final-stage boundaries, with their intersection counted once. The extremal path visits all of them. Its derivative in $w=1-u$ gives the interior sum on the right. A trajectory that misses two or more boundary vertices contributes order at least $w^2$. There is exactly one trajectory missing one boundary vertex, obtained by swapping the last birth and the first death of the extremal path. It visits $(i,j)=(k-1,1)$ instead of $(k,0)$. For $k=2$ the replacement is the zero-cost state $(1,1)$. The trajectory probabilities are equal: the swapped death has probability $(k-1)/k$ and the ensuing birth has probability $1/(k-1)$, versus $1/k$ for the last birth on the extremal path. The relative omitted factor in the first order term is $1/(1-\alpha_{k-1,1})=(k-1)^2$, as claimed.

The numerator product gives the leading coefficient of the Cayley polynomial $(z+1)^dP((z-1)/(z+1))$. Its root exclusion on the entire right half-plane requires additional Hurwitz inequalities. The neighboring exact script pole_value.py tests 180 parameter triples against an independently interpolated equation-(41) numerator and checks the square derivative for $2\le k\le9$.
