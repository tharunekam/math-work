# All-field rigidity on every exponentially large induced subset

The same field-separated Ramsey graph can in addition have the following hereditary properties. Write $H_2$ for the binary entropy function. For any sequence $r=o(k)$:

* For each fixed $\alpha,\delta\in(0,1)$ with $\delta<1/2$ and $H_2(\delta)<\alpha$, **every** induced subset of size at least $n^\alpha$ has at least a $\delta-o(1)$ fraction of erroneous unordered pairs for every arbitrary-diagonal directed rank-$r$ fit over every field.
* For disjoint sets of sizes at least $n^\alpha,n^\beta$, every rank-$r$ directed rectangle has error fraction at least $\delta-o(1)$ whenever
$$
\big(\sqrt{1-\alpha}+\sqrt{1-\beta}\big)^2<2(1-H_2(\delta)).
$$
In particular two disjoint sets of size $n^\alpha$ are covered when $\alpha>(1+H_2(\delta))/2$.

The high-probability all-fields count for a uniform graph is from Peter Nelson, *Almost all matroids are non-representable*, Theorem 2.1, [source](https://arxiv.org/abs/1605.04288), as applied in the separate [uniform edit package](https://github.com/tharunekam/math-work/pull/506). The important extra condition here is that the chosen graph has near-linear-in-$k$ binary rank, near-full exact fitting rank over every other characteristic, and the local law of the same packet. The hereditary thresholds below follow by comparing the sampling probabilities of all the relevant bad patterns to those of a uniform graph.

## One graph for the list of tests

In the original random two-key graph, the probability of **each** specified pattern on an ordered $k$-tuple is at most $(1+o(1))2^{-\binom k2}$ uniformly for fixed layer parameters. This statement of the original construction also holds with the quantitative order adjustment. Consider all the following test events on the $k$-pattern: an upper-triangular support of rank $\le r$ over some field within $e$ disagreements, and a selected first-$a$ by last-$(k-a)$ directed rectangle with the same property. Include every $0\le r,a\le k$ and $0\le e\le\binom k2$. There are $O(k^4)$ events. If an event has probability $p$ on the fair independent-edge graph, its expected density on a tuple in the original graph is at most $(1+o(1))p$. By Markov and a union bound, with probability $1-o(1)$ **every** test of positive $p$ has density at most $k^6 p$. Zero-probability events are empty. Intersect with the quantitative proof's rank, local-statistics and bad-set-count events and perform the same deletions. The uniformly bounded factor $(n_0)_k/(n)_k=1+o(1)$ under deletion shows that the final graph still satisfies all these inequalities with $2k^6p$ on the right. A single graph is thus selected before the field, rank budget, subsets or thresholds are specified.

## Induced sets

Put $K=\binom k2$. With $r=o(k)$, Nelson's bound gives $2^{o(K)}$ supports over the **union of all fields** on $K$ entries: the degree-two dot products for a rank factorization use $2kr=o(K)$ variables and coefficients in $\{0,1\}$. The binomial factor and the logarithmic coefficient-height factor in his theorem contribute $o(K)$ to the binary logarithm, as detailed in the cited edit package. Multiplying by a binary Hamming ball gives
$$p\le2^{-(1-H_2(\delta)-o(1))K}$$
for the uniform probability of proximity within $\delta K$ upper-triangular entries.

If $S$ has $s\ge n^\alpha$ vertices, conditioning all $k$ distinct sampled vertices to lie in $S$ inflates the density of any event by at most $(n)_k/(s)_k$. Its binary logarithm is at most $(1-\alpha+o(1))K$, because $\log_2 n=k/2+o(k)$ and $s$ is exponential in $k$. Together with the polynomial $2k^6$ above this gives an exponentially small bad probability in $S$ under $H_2(\delta)<\alpha$. Any proposed rank-$r$ global fit on $S$ restricts to such a fit on every sampled tuple. The expected upper-oriented error rate on that tuple is bounded by the proportion of unordered pairs in $S$ with one or both orientations erroneous. Thus the latter is at least $\delta-o(1)$, with identical estimates for every subset of the asserted size. There is no enumeration of subsets.

## Rectangles

For fixed $0<x<1$ take $a=\lfloor xk\rfloor$ and $c=k-a$. A rectangular rank factorization uses $(a+c)r=o(ac)$ variables at this proportional split. The same theorem and Hamming bound give fair bad probability at most $2^{-(1-H_2(\delta)-o(1))ac}$. If the disjoint sets $S,T$ have sizes at least $n^\alpha,n^\beta$, conditioning the first $a$ positions into $S$ and the remaining $c$ into $T$ inflates the probability by at most $(n)_k/((|S|)_a(|T|)_c)$. Its binary logarithm is at most
$$
\tfrac12[x(1-\alpha)+(1-x)(1-\beta)+o(1)]k^2.
$$
Consequently the bad probability is exponentially small when
$$\frac{1-\alpha}{1-x}+\frac{1-\beta}{x}<2(1-H_2(\delta)).$$
The infimum of the left side is $(\sqrt{1-\alpha}+\sqrt{1-\beta})^2$; this follows by completing a square or differentiation. The stipulated strict inequality permits a fixed proportional split, including when either exponent equals one by taking a sufficiently nearby interior split. Averaging over the sampled rectangular entries gives the error-fraction conclusion for all directed matrices of the stated rank on the whole cut.

For positive proportional ranks one can retain Nelson's binomial entropy rather than $o(1)$. For example on induced sets and $r\le\rho k$ it is enough that
$$H_2(\delta)+(2+4\rho)\,H_2\!\left(\frac{4\rho}{2+4\rho}\right)<\alpha.$$
This stronger hypothesis includes the cost of counting a union of supports over all fields in the original selection. The more efficient global fixed-field transfer in [the integral approximation note](rank-approximation-profile.md) uses the deterministic local law without that union.
