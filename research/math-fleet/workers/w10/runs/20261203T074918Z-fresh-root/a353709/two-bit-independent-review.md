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

## Recurrence and the projected deficit

Every bit position occurs in infinitely many terms. If a bit $u$ occurred only finitely often, their finite supports would contain only finitely many other bit positions. Choose a different position $v$ absent from those supports. The pair $\{u,v\}$ would then be missing, forcing occurrences of $u$ with gaps at most four in the tail, a contradiction.

Under a hypothetical missing pair write $Z(N),P(N),Q(N)$ for the counts of bare, $U$-tagged, and $V$-tagged terms in a prefix. Deleting the tag is an injection into earlier bare terms, so $Z(N)\ge\max(P(N),Q(N))$ for every $N$. The integers $Z(N)-P(N)$ and $Z(N)-Q(N)$ count the bare base masks whose indicated lift is still unused. On an entire interarrival interval of $U$ of length three (counting its first $U$, excluding its next), exactly one $V$ and one zero occur. On an interval of length four, exactly one $V$ and two zeros occur. Thus at the successive $U$ boundaries both deficits increase by exactly one for each gap of four and otherwise stay fixed. They remain bounded exactly when the projected tail becomes periodic with period three. Indeed, after the last four-step gap the $U$ positions have period three. The unique $V$ then has offset one or two from the preceding $U$, and these offsets cannot decrease because consecutive $V$ occurrences must be separated by at least three steps. Hence they stabilize. In the bounded case all but finitely many observed bare masks eventually receive both tagged lifts, since any permanently pending lift remains a distinct member of the corresponding bounded deficit forever. The other case forces arbitrarily many pending lifts in both classes, with the number measured by the count of four-step interarrivals.

## Degree two and exclusion of cycles

Suppose a bit $i$ has $d$ distinct partners for absent pairs. Write $A$ for the number of center occurrences up to time $N$, $L$ for the number of terms with at least one of the selected partners, and $F$ for the number carrying all of them. Constants in error terms depend only on the finitely many chosen bit positions. Each partner count is $A+O(1)$ by the alternating projection, since the initial finite prefix only contributes a fixed error. Erasing the center injects its terms into terms carrying neither the center nor any partner. Hence $L\le N-2A$. Counting the partners in the $L$ terms gives
$$F\ge dA-(d-1)L-O(1)\ge(3d-2)A-(d-1)N-O(1).$$
Every gap of length four between centers puts every partner at its midpoint, giving the independent bound $F\ge N-3A-O(1)$. Combine the two inequalities with coefficients $3$ and $3d-2$ to obtain $(3d+1)F\ge N-O(1)$. Erasing arbitrary subsets of the partners from the $F$ terms gives $2^dF$ distinct prefix elements avoiding the center. Since $A\ge N/4-O(1)$, this bounds $2^dF\le 3N/4+O(1)$. Taking $d=3$ contradicts $1/10>3/32$. Therefore the absent-pair graph has maximum degree two.

For a center with two distinct partners $u,v$, erasing one partner from every joint term injects into the terms containing the other partner alone, of count $A-F+O(1)$. Thus $F\le A/2+O(1)$. Comparing with $F\ge 4A-N-O(1)$ and $F\ge N-3A-O(1)$ forces $A=2N/7+O(1)$ and $F=N/7+O(1)$. The number of late four-step gaps is $N-3A+O(1)$, each giving one joint term, hence only finitely many three-step gaps contain a joint term. In every remaining three-step gap the two partners occupy its two distinct interior positions. In every four-step gap their projection on the three interior positions is blank, both, blank.

Writing $e_j(t)$ for the zero-one indicator of bit $j$ in term $t$, this rigidity implies the exact late identity
$$e_u(t)+e_v(t)=e_i(t-2)+e_i(t+2).$$
At a center both sides are zero. Across the interior of a three-step gap both sides read $1,1$, and across a four-step gap both read $0,2,0$.

In particular, the absent-pair graph has no finite cycle. Choose a late singleton record outside the finitely many cycle bits, at a time $t$ beyond all their identity thresholds. At time $t$ every cycle vertex is zero. If they are all zero at a time $s\ge t$, the identity and nonnegativity force them all zero at time $s+2$. Hence every cycle bit eventually appears only on the opposite parity. Its gaps, already restricted to three or four, would all have length four. This contradicts its center density $2/7$.

The graph also contains no doubly infinite simple path. Fix a central vertex $i$ of such a path. For every $r$ use the path segment of graph radius $r$ around $i$. Choose a late singleton record outside this finite segment and beyond the identity thresholds. Its common zero row at time $t$ forces all vertices in the radius $r-j$ subsegment zero at time $t+2j$ for $0\le j\le r$, by induction. Throughout this time interval the center can occur only at one parity, hence at most $r/2+O(1)$ times by spacing at least three. Its prefix estimate $2N/7+O_i(1)$ instead forces $4r/7+O_i(1)$ occurrences. The constants for this center are independent of $r$ and of the record time. Letting $r$ grow gives a contradiction.

### No path on five vertices

Suppose $1$--$2$--$3$--$4$ is a path of distinct vertices. On these four vertices write $p_S$ for the prefix count of the exact projected type $S$. The only possible types are empty, $1,2,3,4,13,14,24$. All four individual vertex counts are $2N/7+O(1)$ by the two internal centers and the pair projection. The joint types $p_{13},p_{24}$ each have count $N/7+O(1)$. Consequently $p_2,p_3$ likewise have count $N/7+O(1)$, and $p_1+p_{14},p_4+p_{14}$ each equal $N/7+O(1)$. Erasing vertex 3 injects type 13 into type 1, so $p_1\ge p_{13}$ and $p_{14}=O(1)$. This forces $p_1,p_4$ and, by summing the counts, $p_\varnothing$ all to equal $N/7+O(1)$.

In particular the number $p_\varnothing-p_4$ of observed four-bit-blank bases that have not yet been observed with vertex 4 added remains bounded. If an outside vertex 5 were adjacent to 4, infinitely many terms would contain 5 by infinite bit recurrence. Deleting vertices 1 through 4 from these terms gives infinitely many distinct prior-or-current four-bit-blank bases containing 5, since each base has at most sixteen preimages. None can ever occur with vertex 4 added. This contradicts the bounded difference. Thus no path on five vertices exists. Together with the cycle exclusion and maximum degree bound, the only connected components containing an edge are a single edge, a path on three vertices, or a path on four vertices.

### A path on four vertices is itself impossible

Keep the four-vertex notation. Every sufficiently late exact type $2$ is adjacent to precisely one exact type $3$, and conversely. Indeed, relative to center 3, this type $2$ carries only one of its two leaves 2 and 4. Therefore it is interior to a three-step gap of center 3 and adjacent to precisely one occurrence of 3. This center 3 cannot carry vertex 1, since a joint type 13 must occur at the midpoint of a four-step gap of center 2, two steps away from the nearest 2. Interchanging the ends proves the converse. Thus the late exact types 2 and 3 partition into disjoint adjacent time pairs, of which there are $N/7+O(1)$ by time $N$.

There are finitely many terms carrying both 1 and 4 because $p_{14}=O(1)$. Choose a bit $h$ outside the four and outside the supports of all these exceptional terms. The triple mask $\{1,4,h\}$ is permanently missing. In every sufficiently late matched adjacent pair of types 2 and 3, at least one term must contain $h$. Otherwise the next term would have a fixed missing triple as an admissible competitor even though values tend to infinity. Consequently the total number of $h$-occurrences among types 2 and 3 is at least $N/7-O(1)$.

For any of the seven positive-frequency types $S$, deleting $S$ injects the set of its terms into the four-bit-blank bases. The number of blank bases omitted by this prefix injection is precisely $p_\varnothing-p_S=O(1)$. Restrict to those containing $h$. The number of type-$S$ terms containing $h$ therefore differs by a bounded constant from the number of blank bases containing $h$. This holds for all seven types at once, so their combined number of $h$-occurrences is at least $N/2-O(1)$ by the matched-pair bound. The bit $h$ has spacing at least 3, yielding the contradiction $N/2-O(1)\le N/3+O(1)$.

Thus the absent-pair graph consists of isolated vertices, individual edges, and paths on three vertices. This genuine strengthening does not decide whether an isolated edge or a three-vertex path occurs.

### Extension properties of a surviving three-vertex component

Let $A$ be the center and $B,C$ its leaves. A finite mask is called recurrent when infinitely many terms contain all its bits. For every finite outside mask $H$ disjoint from these three, if $H$ is recurrent, then $H\cup\{A\}$ is recurrent. Also $H\cup\{B\}$ is recurrent if and only if $H\cup\{C\}$ is recurrent, if and only if $H\cup\{B,C\}$ is recurrent.

For the first assertion, erase the three distinguished positions from terms witnessing recurrence of $H$. This yields infinitely many distinct blank bases containing $H$. Since the prefix counts of blank and center terms both equal $2N/7+O(1)$, adding the center is possible for all but finitely many observed blank bases. For the second assertion, if infinitely many terms containing $H,B$ already contain $C$ we are done. Otherwise there are infinitely many exact $B$ terms containing $H$. The exact type counts of $B$ and $BC$ both equal $N/7+O(1)$, so all but finitely many observed exact $B$ terms acquire the lift adding $C$. Interchange $B,C$ for the converse implication; the implications from joint recurrence follow by inclusion.
