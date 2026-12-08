# Quantitative local accuracy at first-moment order

The graph in [the full-order local law](full-order-local-law.md) may be chosen with both total variation distance and chi-square divergence at most $e^{-u(k)}$ for **any prescribed positive $u(k)=o(k)$**, still on $(1-o(1))(k/e)2^{k/2}$ vertices. In the same graph the binary adjacency rank is at most $k\omega(k)$ for any prescribed $\omega(k)\to\infty$, while every arbitrary-diagonal fitting rank in every other field characteristic is $(1-o(1))n$. This is an existence statement. It uses a small order sacrifice before alteration.

## Exponential mixing before alteration

For each fixed layer count $b$ and rank accuracy, the collision proof before deletion actually gives $\mathbb E\chi^2(p_G,u_k)\le e^{-c_b k}$ for all sufficiently large $k$, for some $c_b>0$. The estimate remains valid whenever the initial size is $n_0=bq^2=(1-o(1))(k/e)2^{k/2}$. In the earlier full-order proof, the zero-overlap term controls a pair of disjoint tuples. For ordinary repeat count $s$ with $1\le s\le k/2$, the weighted contribution is bounded by $(s+1) k^{2s}2^{-ks/8}$. From $k/2$ to $k-16\log_2 k$ it is at most $(s+1)k^{-2s}$. The last range is $2^{-\Omega(k\log k)}$ by the small-class count. Thus the excess over one is exponentially small, including the $1+O(k^2/q^2)$ balanced-map conditioning and $1+O(2^{-k})$ Gram or dot-rank inflation.

For small positive overlap the anchor-witness penalty has ratio at most $k^2 2^{k/8}/Q$, exponentially small. Summing the probabilities of these overlaps after their $2^{\binom v2}$ weights gives $e^{-\Omega(k)}$. In the middle range choose $C_b$ in the cutoff with extra margin, giving a total $2^{-\Omega_b(k\log k)}$. In the near-full range the augmented count is bounded by $1+o(1)$ and $B_k\le\exp(-(\log 2)k/2+o(k))$: the change in $\log n_0$ from the exact first-moment order is $o(1)$, entering this exponent as $o(k)$. The neighboring hypergeometric terms decay further. These observations yield the stated exponential expectation. Markov gives $\chi^2\le e^{-c_b k/2}$ except on a probability $o(1)$.

## Adjusting the initial size

Choose $h(k)=2u(k)+\sqrt{k}$, so $h=o(k)$ and $h\to\infty$. Use
$$q=\left\lfloor\sqrt{(k/e)2^{k/2} e^{-h(k)/k}/b}\right\rfloor.$$
All of the rank and key estimates for fixed $b$ apply without a change of threshold order. By the original uniform point bounds and Stirling, the expected number $M$ of monochromatic $k$-sets satisfies
$$\frac{\mathbb E M}{n_0}\le C_b k^{-3/2}e^{-(k-1)h(k)/k}.$$
With probability at least $3/4$ the actual $M$ is at most four times its expectation. Intersect this event with the two high-probability events for rank and local statistics; the intersection has positive probability for sufficiently large $k$. Delete at most $M$ vertices, hitting all bad sets.

Write $a=(n)_k/(n_0)_k$ for the probability that a uniformly sampled injective tuple survives. The union bound gives $1-a\le kM/n_0$. Conditional on survival its distribution is the trimmed graph law. Coupling a full tuple and a surviving uniform tuple yields total variation distance at most $1-a$ between their pattern laws, and each pattern probability on the restricted graph is at most $1/a$ times its original probability. Consequently
$$
\mathrm{TV}(p_{\rm after},u_k)
 \le \tfrac12 e^{-c_b k/4}+1-a,\qquad
1+\chi^2(p_{\rm after},u_k)
 \le a^{-2}(1+e^{-c_b k/2}).
$$
For fixed $b$, both resulting errors are at most $e^{-u(k)}$ for large $k$, since $h(k)-u(k)\ge\sqrt k$ and $u(k)/k\to0$. The binary rank cannot increase under vertex deletion; the other fitting ranks lose at most $2M=o(n_0)$. Taking the same slowly growing layer count and rank parameters as in the field-separation theorem, add these accuracy inequalities to the conditions defining each transition threshold. This preserves the prescribed binary bound and gives the simultaneous conclusions.

For the original unmodified $q$ of the first-moment construction one can instead take $M\le4\mathbb E M$ at fixed $b$ and obtain $\mathrm{TV},\chi^2=O_b(k^{-1/2})$ after trimming. The improved subexponential accuracy is achieved by the explicit factor $e^{-h(k)/k}$ above. These are bounds on the actual output graph's sampled pattern law; they do not determine the growth limit of the maximum-order Ramsey numbers.
