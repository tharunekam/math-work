# The exponential coefficient from the full dot-product count

The layered construction in the absolute-order note attains
$$
\log_2 n=(\sqrt2-1+o(1))k,\qquad
\mathrm{rank}_{\mathbb F_2}A=O(k\log^2 k),\qquad
\inf_{\operatorname{char}F\ne2,\ D\ \mathrm{diagonal}}\mathrm{rank}_F(A+D)=(1-o(1))n .
$$
Here $A$ is an ordinary zero-diagonal graph adjacency matrix and both of its homogeneous-set sizes are below $k$. The range of fields includes all characteristic-zero fields. Using $b$ layers growing sufficiently slowly replaces the $\log^2 k$ multiplier in the binary bound by any prescribed diverging function. For any fixed $\gamma<1$, fixed $b$ with $1-1/b>\gamma$ gives binary rank $O_\gamma(k)$ and odd-field rank at least $\gamma n$ at the same exponential rate.

## A partition inequality

Fix $2/5\le\sigma\le1/2$ and nonnegative reals $x_1,\ldots,x_b$ summing to one. Write
$$
L_\sigma(x,y)=\max_{0\le u\le\min(x,y)}u(x+y-\sigma-u).
$$
Then
$$\sum_{i<j}L_\sigma(x_i,x_j)\le(1-\sigma)^2/4.$$
Equality occurs for two parts of size $1/2$.

Here are the details. The unconstrained quadratic has vertex $(x+y-\sigma)/2$. Consequently $L=0$ for $x+y\le\sigma$, $L=x(y-\sigma)$ for $y\ge x+\sigma$, $L=y(x-\sigma)$ for $x\ge y+\sigma$, and $L=(x+y-\sigma)^2/4$ in the remaining region. These formulas show that, for fixed $x$, the function of $y\ge0$ is convex: its middle quadratic joins the exterior linear pieces with the same first derivatives. Since its value at zero is zero, it is superadditive. If the two smallest positive parts sum to at most $\sigma$, merge them. Their mutual term was zero and their terms with every other part weakly increase, so it suffices to prove the upper bound after merging. At most four positive parts remain, as the two smallest among five or more sum to at most $2/5$.

One part has zero loss. Two have loss at most $(1-\sigma)^2/4$. In the remaining cases all pair sums exceed $\sigma$. Write $S=\sum x_i^2$. Since $4L_\sigma(x,y)\le(x+y-\sigma)^2$ here, the sum of these quadratic bounds for $h$ parts is
$$
(h-2)S+1-2(h-1)\sigma+\binom h2\sigma^2.
$$
For $h\ge3$ this is at most $(1-\sigma)^2$ whenever $S\le2\sigma-(h+1)\sigma^2/2$.

For four parts, the three smallest have sum at least $3\sigma/2$ by adding their three pair sums. Thus $S\le\max x_i\le1-3\sigma/2\le2\sigma-5\sigma^2/2$, since $(5\sigma-2)(1-\sigma)\ge0$.

For three parts let $x\ge y\ge z$. If $x-z\le\sigma$, use
$$3S-1=(x-y)^2+(y-z)^2+(x-z)^2\le2(x-z)^2\le2\sigma^2.$$
The desired $S\le2\sigma-2\sigma^2$ follows from $(4\sigma-1)(1-2\sigma)\ge0$.

It remains that $x-z>\sigma$. If $y-z>\sigma$ as well, the losses involving $z$ are $z(x-\sigma)$ and $z(y-\sigma)$. Bound the other one by the unconstrained quadratic. Four times the total, minus $(1-\sigma)^2$, is then at most $z(2-6\sigma-3z)\le0$.

If $x-z>\sigma\ge y-z$, use the exact loss $z(x-\sigma)$ for the first/last pair and the quadratic upper bound for the other two. Set $u=y+z-\sigma$, so $0\le u\le2z$ and $x=1-\sigma-u$. Four times the total, minus $(1-\sigma)^2$, is at most
$$z(2-6\sigma+z)+u(u-4z).$$
The second term is nonpositive. Also $z<x-\sigma\le1-2\sigma$, so $2-6\sigma+z\le3-8\sigma\le0$. This finishes the partition bound.

## Applying the inequality to the graph

Use $D=\lfloor\sigma k\rfloor$, $d=D-\lceil5\log_2k\rceil$, $b=\lfloor\log_2k\rfloor$, and all graph distributions of the absolute-order note. The row-space probability estimate retains the cap on the rank deficiency $j$. For $a,c$ independent uniform left and right labels, expose the smaller side. This gives the bound for a monochromatic bipartite cut, in either prescribed color,
$$
C(k+1)2^{-ac+
\max_{0\le j\le\min(a,c)}j(a+c-d-j)}.
$$
For the permuted consecutive connectors in dimension $D$ this remains an upper bound times $1+o(1)$ by conditioning on distinct nonzero labels on each side. For within-layer $s_i$-sets the monochrom probability is at most $C2^{-\binom{s_i}2}$. All these events are independent. Put $x_i=s_i/k$. As $u\le\min(x_i,x_j)$, the change from $d/k$ to $\sigma$ in $L$ is at most $O(\log k/k)$ per pair. For all sufficiently large $k$ the entire loss is at most
$$
k^2(1-\sigma)^2/4+O(b^2k\log k).
$$
Here the elementary Gaussian-binomial and without-replacement factors are also absorbed in the uniform error. This gives monochrom probability per fixed $k$-set and color at most
$$2^{-[1/2-(1-\sigma)^2/4]k^2+O(b^2k\log k)}.$$
The number of choices satisfies $\binom nk\le 2^{\sigma k^2+O(k\log b)}$. The strict exponent inequality $1/2-(1-\sigma)^2/4>\sigma$ holds precisely for $0\le\sigma<\sqrt2-1$. One can take $\sigma=\sqrt2-1-k^{-1/3}$ for all sufficiently large $k$: its gain is of order $k^{5/3}$, whereas $b^2k\log k=O(k\log^3 k)$. The expected number of monochromatic $k$-sets tends to zero. All deterministic binary and odd-field rank bounds from the construction continue to hold.

The balanced two-layer selection shows that this particular partition upper bound loses exactly $(1-\sigma)^2/4$. This is a boundary for the displayed first-moment estimate. It does not assert an optimal graph order or an impossibility result for a different construction.
