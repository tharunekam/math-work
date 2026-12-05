# A prescribed Sidon prefix with many forbidden gaps at quadratic-logarithmic span

For an unbounded sequence of cardinalities $f$, there are $f$-point Sidon sets $F$ with

$$
 \max F=O(f^2\log f),\qquad
 [1,L]\cap\mathbb Z\subset F-F,\qquad L=(1+o(1))f\sqrt{\log f}.
$$

Every Sidon continuation of such a prefix has its $j$th new point at least $\max F+j(L+1)$ for $j\ge1$. The span estimate concerns the endpoint. It imposes no bounds on the earlier dyadic ranks.

## A repair block for a finite Sidon set

Let $A\subseteq[0,M)$ be a finite Sidon set of integers, and fix $1\le L<M$. Write $d_1,\ldots,d_R$ for the positive integers at most $L$ missing from $A-A$. There is a Sidon superset $F$ beginning with the ordered set $A$, having exactly $|A|+2R$ marks, realizing every gap through $L$, and satisfying

$$
 \max F=O\!\left(M(1+R)+R^3\right).
$$

For $R=0$ there is nothing to add. Otherwise build a separate Sidon block $W$ containing one pair at each prescribed distance $d_i$. Keep all distances between points from different pairs strictly greater than $M$. Before adding the next pair $x,x+d$, its gap $d$ is missing from $W$ because earlier pairs realize different gaps and cross-pair gaps exceed $M$.

With $k$ points in $W$, at most
$$
 T(k)=(2k+3)k(k+1)/2+8k
$$
positions $x$ violate Sidon uniqueness or meet an old point of $W$. This follows by counting cross-family collisions among the pair sums of $W$, the sums $x+(W\cup(d+W))$, and the three sums $2x,2x+d,2x+2d$ as in the [initial-gap construction](GAP-OBSTRUCTION.md). For each $z\in W$, proximity of $x$ or $x+d$ to $z$ forbids at most $2(2M+1)$ further integer values. Consequently an $x$ can be chosen from zero to $T(k)+2k(2M+1)$. No lower endpoint grows between stages. With
$$
 Q=T(2R)+4R(2M+1)+L
$$
the completed $W$ lies in $[0,Q]$. Its only positive gaps at most $M$ belong to the missing list, so its positive differences and those of $A$ are disjoint.

Set $t=2M+\max W+1$ and $F=A\cup(t+W)$. The old–old sums are below $t$. Mixed sums lie in $[t,t+M-1+\max W]$, below $2t$, and sums of two new marks are at least $2t$. Within the mixed family a collision with distinct endpoints would imply that $A$ and $W$ share a positive gap. Thus distinct unordered pairs give different sums, every new mark exceeds every old one, and $\max F\le 2M+2Q+1$. Since $L<M$, this proves the claimed span.

## Applying the cyclic ruler

Use the prime $p$ and a minimizing cyclic cut of the [initial-gap construction](GAP-OBSTRUCTION.md), with $M=p(p-1)$ and $|A|=p-1$. For any $1\le L<M$, the number of gaps needing repair obeys

$$
 R\le\lfloor L/p\rfloor+\lfloor L/(p-1)\rfloor+\frac{L(L+1)}{2p(p-1)}.
$$

For $L=\lfloor p u\rfloor$ with $1\le u\le\sqrt p$ and $L<M$, this gives $R=O(u^2)$, $|F|=p-1+O(u^2)$, and $\max F=O(p^2u^2)$. Indeed, $R^3=O(u^6)=O(p^2u^2)$. This includes the entire range $1\ll u\ll\sqrt p$ where $|F|\sim p$ and $\max F=O(L^2)$. Take $u=\sqrt{\log p}$, where the logarithm is natural, to obtain the stated quadratic-logarithmic example along odd primes.

The file `gap_tradeoff.py` constructs the repair block and separately checks every unordered sum, every positive difference, and every desired gap. Run `python3 gap_tradeoff.py --self-test` in this directory to reproduce `gap-tradeoff-examples.json`.
