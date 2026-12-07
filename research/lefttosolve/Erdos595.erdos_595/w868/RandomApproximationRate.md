# A uniform obstruction to finite-coordinate density thresholds

This written supporting result tests one proposed extraction from random forcing. It leaves the original Erdős 595 existence question open. Its arguments use finite cylinders and elementary probability. Lean verification remains pending.

## A sufficient quantitative condition

Let the Boolean edge events $B_{uv}$ describe a graph forced to be $K_4$-free below a positive condition $p$, with every $B_{uv}$ implying $p$. For each vertex $v$ choose a finite coordinate set $F_v(n)$ of size at most $n$. Vertices of a ground graph $H_n$ are pairs $(v,a)$, where $a$ assigns binary values to $F_v(n)$.

Join two such vertices when their original vertices differ, their assignments are compatible, and

$$
\mu(B_{uv}\mid C_a\cap C_b)>1-\frac{2^{-2n}}6.
$$

Then $H_n$ is $K_4$-free. In a purported four-clique, the four assignments have a compatible union and determine a positive cylinder $C_*$. For each of the six pairs, passing from its pair cylinder $C_{ij}$ to $C_*$ fixes at most $2n$ additional coordinates. Hence

$$
\mu(B_{ij}^{\mathsf c}\mid C_*)
\leq 2^{2n}\mu(B_{ij}^{\mathsf c}\mid C_{ij})<\frac16.
$$

The union bound gives positive conditional probability to the intersection of all six edge events. This contradicts the assumed forced $K_4$-freeness. The estimate uses only the ratio of the two cylinder measures and requires no synchronization of the vertex supports.

For this construction to detect every actual edge, each positive edge event would need sufficiently accurate finite-coordinate conditional probabilities at some level. Ordinary convergence of conditional expectations does not supply that quantitative property. The following event defeats the proposed threshold for every choice of the finite coordinate sets.

## A positive event defeating every finite-coordinate choice

Partition the countable coordinate set into disjoint finite blocks $D_k$, for $k\geq1$, with $|D_k|=k+1$. Let $A_k$ be the event that every bit in $D_k$ is zero, and put

$$
B=\bigcap_{k\geq1} A_k^{\mathsf c}.
$$

The union bound gives

$$
\mu(B)\geq1-\sum_{k\geq1}2^{-(k+1)}=\frac12.
$$

Let $C$ be any cylinder fixing $m$ coordinates. Those coordinates meet at most $m$ of the disjoint blocks. One of $D_1,\ldots,D_{m+1}$ is therefore disjoint from the fixed coordinates. For that block, $|D_k|\leq m+2$, and $A_k$ is independent of $C$. Since $B\subseteq A_k^{\mathsf c}$,

$$
\mu(B\mid C)
\leq1-2^{-|D_k|}
\leq1-2^{-(m+2)}.
$$

In particular, a compatible pair of assignments on sets of size at most $n$ fixes at most $2n$ coordinates. Its conditional probability satisfies

$$
\mu(B\mid C_a\cap C_b)
\leq1-2^{-(2n+2)}
<1-\frac{2^{-2n}}6.
$$

Thus the quantitative extraction accepts no edge with Boolean value $B$, for any level and any finite-coordinate choices. A graph name on two vertices with this single Boolean edge is already a counterexample to automatic edge detection. The positive condition $p=B$ forces that edge to exist.

This establishes a specific limit of the quantitative proposal. Changing the enumeration or taking a subsequence of coordinate truncations cannot repair it. The synchronized-support theorem in RandomLocalDescent.md continues to use the fixed threshold $5/6$, with its separate compatibility argument controlling the extra conditioning.
