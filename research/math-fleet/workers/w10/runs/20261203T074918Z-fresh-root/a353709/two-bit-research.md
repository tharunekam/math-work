# A353709 · two-bit omissions

This note concerns the exact OEIS greedy sequence. Write a natural number as its finite set of 1-bit positions. The support of every three consecutive sequence terms is pairwise disjoint. At each stage the already chosen family is closed under taking subsets, since a proper subset of a new choice would have been a smaller admissible choice if still unused. The values tend to infinity because they are distinct. [Source](https://oeis.org/A353709) · [Registered target](https://github.com/lefttosolve2/open-math-agents/blob/a863f1f4d19cd28d108a7c9d19934c556da2caff/statements/oeis-a353709.lean)

## Projected letters for a missing pair

Suppose the mask with bit positions $u,v$ is absent. No term can contain both positions, by subset closure. Project a term to one of the letters $0,U,V$ by its intersection with this pair. Eventually there are no adjacent zero letters. Indeed, after two zero letters the missing mask is admissible and forces the next term to be no larger than itself; injectivity permits only finitely many such steps. Within the resulting tail:

1. Any two successive nonzero letters are separated by at most one zero. They must be different, since the same bit cannot recur at distance one or two. Consequently the nonzero letters alternate.
2. There are no three consecutive nonzero letters. The first and third would repeat a bit at distance two.
3. Each fixed letter $U$ or $V$ recurs after exactly three or four steps. Equivalently, the distances between consecutive nonzero letters belong to $\{1,2\}$, and two consecutive distances cannot both equal one. The counts of $U$ and $V$ differ by at most one on every interval of the tail.
4. Every sufficiently large singleton record $H$ is immediately preceded and followed by opposite nonzero letters. Moreover the following value is smaller than $H$: it is disjoint from $H$, and if above $H$ it would be a new singleton record, giving two consecutive zeros.

There is also a restriction at distance three. At a record time $t$, put $Z=a(t-2)$, $X=a(t-1)$ and $Y=a(t+1)$. Then $Y$ shares a bit with $Z$. Indeed $Y<H$ and $Y$ was still unused when $H$ was chosen. Since $Y$ is disjoint from $X$, disjointness from $Z$ as well would have made $Y$ a smaller admissible choice at time $t$.

## A common two-colouring for the entire range

There exists a two-colouring of the bit positions such that **every finite monochromatic mask appears**. Equivalently, every permanently missing finite mask meets both colours. This applies to all masks simultaneously and uses numeric greedy minimality.

Take an increasing sequence of singleton record times $t_j$ with record values tending to infinity. Such records exist since the sequence is unbounded and the first term using a previously unseen high bit is its singleton. By diagonal extraction over countably many coordinates, pass to a subsequence on which membership in $a(t_j-1)$ and $a(t_j+1)$ stabilizes at every bit. Call the two limiting sets $R$ and $S$. They are disjoint, since these terms are two positions apart.

For any missing finite mask $M$, eventually the record uses a bit outside $M$ and the two values at times $t_j+1,t_j+2$ exceed $M$. Minimality at $t_j+1$ shows that the predecessor $a(t_j-1)$ must intersect $M$. Minimality at $t_j+2$ shows that $a(t_j+1)$ must intersect $M$. Stabilization on the finite set $M$ proves that $M$ meets both $R$ and $S$. Colour $R$ red and its complement blue. A red mask avoids $S$ and a blue mask avoids $R$, so both kinds appear. In particular the graph whose edges are missing two-bit masks is bipartite.

## Why a cubic growth estimate and the projected word do not suffice

Here is an infinite sequence beginning with $0,1$. It has distinct terms, pairwise-disjoint bit supports in every consecutive triple, subset-closed prefixes, all powers of two, first crossings of power-of-two thresholds at their singletons, and growth $O(n^3)$. It omits 3. The sequence violates full greedy minimality.

Partition the positions above bits 0 and 1 into three tracks. Define $E_c(j)$ by sending bit position $h$ of $j$ to position $2+s(c)+3h$, where $s(0)=0$, $s(2)=1$ and $s(1)=2$. This preserves subset inclusion and numeric order, and $E_c(j)=O(j^3)$. Start with the six values $0,1,2,4,8,16$. Index the remaining tail locally by $t=0,1,\dots$. Place the exceptional term $9$ at $t=1$. For every $m\ge0$ use the following blocks. The listed entries occupy times $12m+t_0,12m+t_0+3,12m+t_0+6,12m+t_0+9$ in that order; their high parts are all from track $c$.

| $c$ | $t_0$ | Four entries, with $e=E_c(2m+2),\ o=E_c(2m+3)$ |
| --- | --- | --- |
| 0 | 0 | $e,\ 2+e,\ o,\ 1+e$ |
| 1 | 4 | $e,\ 2+e,\ o,\ 1+e$ |
| 2 | 2 | $e,\ 1+e,\ o,\ 2+e$ |

These blocks and $t=1$ partition all tail positions. In the tail, low projected letters repeat $0,U,0,V$; all ordinary tail terms at time $t$ have their high bits in track $t\bmod3$. The exceptional 9 has supports 0 and 3. Both are absent from the two preceding and two following terms; direct inspection also handles the prefix transition. Each track's untagged codes increase from 1, supplied in the initial six values. Every even code later supplies both tags after its untagged occurrence. Proper subcodes of an even code are even, so all proper tagged subsets are present before a new tagged value. The exceptional 9 has its two singleton subsets already. Every power of two occurs at the corresponding power-of-two code in its track, and their first occurrences follow physical bit order $0,2,1$ among track labels at each new bit level. Thus the first value reaching any new dyadic threshold is that threshold itself (ordinary running maxima can be composite). The code grows at most linearly with position; hence the complete sequence has the stated cubic bound.

This construction does not satisfy the common two-colouring theorem above. Taking any high bit from each of the three tracks gives a triangle of absent two-bit masks. It therefore cannot adjudicate the combined force of the common two-colouring property and the cubic bound. The unrestricted two-bit conclusion remains open in this note.

### A finite certificate with an explicit horizon

For every integer $h\ge1$ there is a prefix of length at most $2^{h+2(2^h-1)}+2$ and a two-colouring of the first $h$ bits such that every monochromatic low mask has occurred in that prefix. In particular this prefix contains at least $2^{\lfloor h/2\rfloor}+2^{\lceil h/2\rceil}-1$ distinct values below $2^h$.

To prove it, examine the first crossings of $2^k$ for $h\le k\le h+2(2^h-1)$. Each gives an index $t$ with $a(t)=2^k$. A crossing is bad if either $a(t+1)$ or $a(t+2)$ is less than $2^h$. There are at most $2^h-1$ positive low values, and 0 cannot recur. Each low value can contaminate at most two crossings. Hence at least one crossing is good. With $X=a(t-1)$, colour the low bit positions in $X$ red and the remaining positions blue. A blue mask disjoint from $X$ and the fresh record would be an eligible alternative to $a(t+1)$, so it has already occurred. Likewise a red mask is disjoint from $a(t+1)$ (whose distance from $X$ is two) and the record, and it has already occurred by $a(t+1)$, by minimality at time $t+2$. By injectivity, the first crossing of $2^k$ has index at most $2^k$. Among partitions of $h$ coordinates, the most balanced sizes minimize the sum of the two powers of 2. The bound measures prefix length in terms of the number of low positions.

In particular, the graph of unobserved pairs on the first $h$ bits in this explicitly bounded prefix is already bipartite. The globally missing graph is a subgraph, and the stronger family-wise two-colouring statement follows by the infinite binary tree lemma applied to these finite colouring constraints.
