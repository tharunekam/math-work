# A fixed hypercube factor gives unimodal exact spheres at every principal modulus

Let $H_n(z)=\sum h_n(d)z^d$ be the actual signed sphere polynomial in MO515077. There is an absolute integer $M$ such that, for **every** $n\ge2$ and every $m\ge M$, the coefficients of $(1+z)^{2m}H_n(z)$ strictly increase to their maximum and strictly decrease afterwards, allowing one pair of equal consecutive maxima. Equivalently the Cartesian product of the registered signed Cayley graph with the same fixed hypercube of dimension $2M$ has unimodal ordinary, unbinned distance spheres at every modulus. Indeed product distances add and the hypercube has exactly $\binom{2m}{i}$ points at distance $i$.

The statement holds for all finite connected graphs from a uniform family of vertex expanders. It compares adjacent radii of the modified graph at every position, including the center, with one fixed polynomial multiplier independent of the modulus. The original unsmoothed adjacent comparison remains open.

**Expansion estimates.** Write $p_i=h_n(i)/|G_n|$, extended by zero to all integer indices, $F(j)=\sum_{i\le j}p_i$ and $S(j)=\sum_{i\ge j}p_i$. Use a common vertex expansion factor $\lambda=1+c>1$ on sets of mass at most one half (Selberg congruence property for these four fixed moves). If $F(j)\le1/2$ then $F(j+1)\ge\lambda F(j)$. If $S(j)\le1/2$ then $S(j-1)\ge\lambda S(j)$, since the closed neighborhood of the tail lies inside the previous tail. Let $a$ be the first radius with $F(a)\ge1/2$. The mass of $|i-a|>K$ is at most $\lambda^{-K}$, by iterating from the ball of radius $a-1$ and the tail starting at $a+1$.

**Kernel estimates.** Put $b_s=\binom{2m}{m+s}/\binom{2m}{m}$ for $|s|\le m$, zero elsewhere, and $w_k=b_{k-1}-b_k$ for $1\le k\le m+1$. These weights are positive and at most one. For all sufficiently large $m$ and $1\le k\le m^{1/3}$,
$$
 w_k=b_{k-1}\frac{2k-1}{m+k}\ge\frac{1}{4m}.
$$
For $|s|\le m^{1/3}$, $b_s\ge1/2$, as follows from the product of the consecutive ratios or the bound $1-b_s\le\sum_{i=1}^{|s|}(2i-1)/m=s^2/m$. In the same range the central second difference is
$$
 b_{s-1}-2b_s+b_{s+1}
 = b_s\frac{4s^2-2m-2}{(m+1)^2-s^2}\le-\frac{1}{8m}.
$$
At any index its absolute value is at most four.

Choose $K=K(m,c)$ of order $\log m$ with $c\lambda^{K-1}>8m$ and $\lambda^{-K}<1/(128m)$. Enlarge $M$ until $2K\le m^{1/3}$ for every $m\ge M$. These conditions are constructive for any given uniform $c$. Define $q_j=\sum_i p_i b_{j-i}$. Up to a normalization and a shift by $m$, these are the required coefficients.

**Both outer regions have a strict sign.** By symmetry of the kernel,
$$
 q_{j+1}-q_j=\sum_{k=1}^{m+1}w_k(p_{j+k}-p_{j+1-k}).
$$
For $j+K\le a$ and $F(j)>0$, the total negative contribution is at most $F(j)$. The positive term at $k=K$ alone is at least $c\lambda^{K-1}F(j)/(4m)>F(j)$. This follows by growing the early ball to $j+K-1$ and then counting its outer sphere. If $F(j)=0$, the sign is positive whenever the shifted binomial support first meets the nonempty original support and until $j=0$. For $j\ge a+K$ the argument in reverse uses $S(j+1)$. Specifically $p_{j+1-K}\ge c\lambda^{K-1}S(j+1)$ by expansion of the far tails. Beyond the last original radius the sign is still negative while the two shifted supports overlap. This gives strict monotonicity on both outer regions of the nonzero coefficient sequence.

**At the center the first differences strictly decrease.** If $|j-a|\le K$ and $|i-a|\le K$, then $|j-i|\le2K$ and the second difference of $b$ is at most $-1/(8m)$. The other indices have total mass $\epsilon\le\lambda^{-K}$. Hence
$$
 q_{j-1}-2q_j+q_{j+1}\le-(1-\epsilon)/(8m)+4\epsilon<0 .
$$
Combining the strict outer signs with this strict central concavity proves the assertion, including uniqueness of a possible flat step. It also covers the original levels with repeated heights and very small diameters.

The uniform expansion reference is Lubotzky, *Expander graphs in pure and applied mathematics*, Theorem 2.12 and the following congruence Cayley graph application, https://www.cs.princeton.edu/~zdvir/expanders/lubotzky%20survey.pdf .
