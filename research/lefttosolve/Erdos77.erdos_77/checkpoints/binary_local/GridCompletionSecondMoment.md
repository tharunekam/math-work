# Independent completion of row-and-column products

Let two finite colored graphs have vertex sets of sizes $N$ and $M$. On the $N\times M$ grid retain any prescribed colors within rows and within columns. Color each remaining unordered pair independently and fairly. A transversal is a set of $t$ cells using each row and each column at most once. All edges of a transversal are fresh. The row and column graphs can even vary across individual fibers.

There are $(N)_t(M)_t/t!$ transversals when $t\le\min(N,M)$, where $(n)_t$ is the falling factorial. One color is sufficient for the following obstruction. With $X$ the number of red transversals and $p=2^{-\binom t2}$,
$$
\mathbb E X=p(N)_t(M)_t/t!.
$$
Two transversals sharing $l$ cells are simultaneously red with probability $p^2 2^{\binom l2}$. These formulas are independent of the prescribed colors. The Lean module `RamseyGridTransversals.lean` stages the exact integer completion counts, including pair intersections, and the total for ordered transversals.

For fixed $S$ and $U\subseteq S$ of cardinality $l$, a uniform transversal $T$ contains $U$ with probability $(t)_l/[(N)_l(M)_l]$. Count possible remaining rows, columns and their bijections. Pairs sharing at most one cell have independent red events. Bounding the frequency of intersection size $l$ by summing over the $l$-subsets of $S$ gives
$$
\frac{\operatorname{Var}X}{(\mathbb E X)^2}\le
\sum_{l=2}^t \binom tl\frac{(t)_l}{(N)_l(M)_l}
       (2^{\binom l2}-1).
$$
Suppose $N,M\ge2t$ and $t\ge2$. Write $\delta=4t^2 2^{(t-1)/2}/(NM)$. The $l$th term is at most $\delta^l/l!$, since $(N)_l(M)_l\ge(NM/4)^l$ and $2^{\binom l2}\le(2^{(t-1)/2})^l$. Chebyshev therefore gives $\Pr(X=0)\le\delta^2/(1-\delta)$ whenever $\delta<1$. The probability of avoiding both colors is no larger.

In particular, along a sequence with $t=k+l$, $N\ge a^k$, $M\ge a^l$, $a>\sqrt2$, and $\min(N,M)\ge2t$, the probability of obtaining a $(t,t)$-avoider tends to zero. On a hypothetical subsequence of critical graph sizes with $\limsup R(k,k)^{1/k}>\sqrt2$, choose $N=M=R(k,k)-1$ and $t=2k$. Passing to scales exceeding any intermediate base $a>\sqrt2$ gives the same conclusion for the random square construction. A specially correlated or rare completion can still act differently. The variance estimate currently has a mathematical proof in this note, while a clean kernel receipt is required before assigning verified status to any Lean source.

The second-moment argument is the standard clique-overlap calculation for a random graph, here restricted to product transversals. It addresses the specific random cross-scale construction and does not determine the limit in Erdős 77.
