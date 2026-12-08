# Every odd cycle of the two longest distance graphs has linear length in a failure

Use the [third-distance linear cover count](third-distance-linear-cover.md). Let $V$ be the vertices of any odd cycle in the graph of diameter edges and second-distance edges combined. Write $s$ for the number of its diameter endpoints and $t$ for its ordinary vertices. In a failure of the ordinary assertion, with $n$ sites,

$$n+11\le168s+7t\le168|V|.$$

In particular the top-two graph is bipartite or has odd girth at least $\lceil(n+11)/168\rceil$. The deduction below deals with mixed cycles, whose edges can have either of the two lengths.

Normalize the second distance to one, and write $D>1$ for the diameter. For every diameter edge $uv$, at least one of the following holds.

1. An endpoint belongs to $V$.
2. An endpoint is a diameter neighbor of a vertex of $V$.

If both failed, all vertices of $V$ would lie in both unit disks about $u,v$. With origin at the midpoint of $uv$ and horizontal axis $uv$, a point $(x,y)$ in their intersection satisfies
$$x^2+y^2+D|x|+D^2/4\le1.$$
Consequently $x^2+y^2+|x|+1/4<1$, so it lies strictly inside both unit disks about $(-1/2,0),(1/2,0)$. Each closed half of this smaller-base lens has diameter at most one and any unit pair in that half includes a base corner, by the [unit half-lens argument](all-joined-double-stars-six-diameters.md). The two base corners are outside the original $D$-base lens. Thus two points of the same closed half of the $D$-base lens are strictly less than one apart. Every cycle edge must connect strictly opposite sides of $uv$, which contradicts oddness.

For each $w\in V$ incident to a diameter, include $w$ and its at most two **nonpendant** diameter neighbors in a set $F$. To check the two-neighbor bound, order the $D$-neighbors about $w$. They lie on a short arc of its $D$-circle of angular width at most $\pi/3$, as their pairwise distances are at most $D$. A neighbor strictly between the extreme directions cannot have another diameter mate $p\ne w$. Indeed $|p-w|>0$ and the distances from $p$ to the two extreme neighbors are at most $D$. By the cosine rule, directions on the $D$-circle seen at distance at most $D$ from $p$ occupy the closed angular interval with cosine at least $|p-w|/(2D)>0$, of width strictly smaller than $\pi$. Between any two distinct such directions on the short arc the inequality is strict. Hence the supposed intermediate neighbor would be strictly closer than $D$ to $p$.

Every diameter edge meets $F$. This is immediate if it meets $V$. Otherwise its endpoint adjacent to a $w\in V$ by a diameter cannot be pendant, since it also belongs to the edge under consideration, with its other endpoint outside $V$. Thus $F$ gives a diameter cover of size $k\le3s$. The earlier [effective-center estimate](two-rank-odd-cycle-cover-bound.md) gives at most $7k-1$ diameter endpoints when the second class is frequent.

The ordinary cycle vertices possessing an ordinary unit mate cover all ordinary unit edges. Otherwise the line of a disjoint ordinary unit edge would strictly separate every edge of $V$, by the unit-base [physical half-lens lemma](DiameterHalfLens.lean). Therefore the third-distance count applies with at most $t$ added ordinary sites, proving $n\le56k+7t-11\le168s+7t-11$. If the cycle contains only diameters, the cycle itself is already a diameter cover, and the constant improves to 56 as in the preceding note.

This finite, explicit estimate is a paper consequence. The numerical inequalities below the geometric incidence statements can be checked separately in Lean.
