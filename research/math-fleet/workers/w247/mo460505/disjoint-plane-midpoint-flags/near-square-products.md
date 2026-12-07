# Balanced sides and one missing Latin-square row

Let $A$ be a nonempty set of physical centers in the proposed 133-point Steiner geometry. If every $L_a$, $a\in A$, interchanges two nonempty disjoint sets $B,C$, then **$|A|\le14$**, without any bound on the size of the two sides. In particular $AB=C$ with $|B|=|C|$ and $B\ne C$ can occur only for at most fourteen centers: for overlapping sides apply the same assertion to $B\setminus C$ and $C\setminus B$.

For a full Latin rectangle on $m$ columns and $m$ symbols with $m-1$ disjoint physical row labels, **$m$ is one of 2, 3, 4 and 8**. At even size the missing abstract row completes the Latin square of an elementary abelian 2-group. The case $m=3$ occurs within a single physical STS(13) via an alternating hexagon. The statement about the missing row is a combinatorial completion; it does not require a single physical center realizing that row.

Without any disjointness hypothesis, for $m\ge3$ and $|A|=m-1$, $|B|=m$, equality $|AB|=m$ forces either this disjoint rectangle or $AB=B$ with $B$ a closed subsystem of odd size $3,13$ or $133$. In particular $|AB|\ge m+1$ for all other $m\ge3$.

## A plane containing two row centers

Suppose $B,C$ are disjoint sides interchanged by each $L_a$. No center is in either side, because it is fixed by its own involution. In any plane $H$ containing a center, the two sides have equal intersection sizes $r$ there. Write $t=|A\cap H|$. For $r>0$, distinct row centers send a fixed point of $B\cap H$ to different points of $C\cap H$, so $t\le r$. If $t\ge2$ and $r>0$, the line on two row centers misses both sides, since its third point could not map to a row center from one of the sides. In the remaining ten local points the matchings of the two rows have alternating cycles of lengths ten, or four and six. Their invariant union of $2r$ side points consequently gives $r\in\{2,3,5\}$.

At $r=3$, three rows cannot occur: their nine transversal lines on nine points exceed the local maximum of eight. At $r=5$, three rows would be the complement of the ten side points, hence the entire line on the first pair. The cubic graph of that line on the ten remaining points is nonbipartite in every case, contradicting the two sides. Thus $t=2$ whenever $H$ contains two row centers and any side point. All the local checks are in [the finite verifier](translation-centers.cjs).

Fix $b\in B$ and one row $a$. Every other row determines a different one of the thirteen planes on $ab$. This proves $|A|\le14$.

## The missing matching

Now take $|A|=m-1$, $|B|=|C|=m$ with disjoint sides. The covered entries of the $B$-by-$C$ array miss exactly one cell in each row and each column. Index $B=\{b_i\}$ and $C=\{c_i\}$ so that the missing matching consists of $(b_i,c_i)$. For each physical row center $a$, define a permutation $\pi_a$ on the indices by $ab_i=c_{\pi_a(i)}$. It has no fixed point.

For any plane with side points and at least one row center, the $r$ side points from either class admit $t$ row permutations there. Since at most one cell per row of the array is missing globally, $r-1\le t\le r$. If $t=r$, all the local cells are covered. If $t=r-1$, each local $b_i$ is accompanied by its missing $c_i$ and conversely. Given any distinct indices $i,j$, the physical plane through $b_i,b_j,c_i$ is well-defined, since a line on these three would make $b_jc_i=b_i$ rather than a row center. This plane contains that row center $b_jc_i$ and includes a missing cell, so $r=t+1$. By the two-center bound, either $r=2,t=1$ or $r=3,t=2$. In both cases it contains $c_j$ as well. The resulting index subsets form a pairwise balanced design with blocks of sizes two and three: any plane giving a deficient block on a pair $i,j$ must contain $b_i,b_j,c_i$, hence is unique.

All physical row centers outside the block on $i,j$ are paired. Indeed adjoining any such center to $b_i,b_j$ gives another plane. It cannot be deficient, so $r=t=2$ and the second local row intercalates with the first in those two columns. Every outside row is in just one such pair. If the deficient block size is $r$, the number of outside rows is $(m-1)-(r-1)=m-r$, so $r$ has the parity of $m$.

At even $m$ every block is a pair. For each $a$ and index $i$, the block on $i,\pi_a(i)$ contains $a$, and that row is the transposition of the two indices there. Thus every $\pi_a$ is an involution. At any pair of physical rows and any column, the containing plane cannot be deficient (a deficient pair has just one row), hence its two rows intercalate. Every relative row permutation is therefore an involution as well. Adjoin the identity row of the missing matching. The row permutations commute, generate a transitive elementary abelian 2-group, and its action is regular. Thus $m$ is a power of two. The global fourteen-center bound gives $m\le15$, leaving $2,4,8$.

At odd $m$ each block is a triple, with two row centers giving inverse 3-cycles on its indices. For each pair of rows, the relative permutation has 3-cycles precisely on their common deficient triples, and all other cycles are 2-cycles from full intercalates. It has no fixed points. Since $m$ is odd the two rows thus share an odd number of deficient triples, in particular at least one. There are $m(m-1)/6$ index triples in the pairwise balanced design; each belongs to only one pair of row centers. Therefore
$$
 \binom{m-1}{2}\le\frac{m(m-1)}6,
$$
which forces $m\le3$. An alternating six-cycle of two point matchings gives this rectangle by taking the two alternating vertex classes. The local tables have 39 and 24 such hexagons, respectively, when each pair of colors is counted once.

## When the sets may overlap

For arbitrary $A,B$ of sizes $m-1,m$ with $C=AB$ also of size $m$, every involution $L_a$ maps $B$ onto $C$ and $C$ onto $B$. If $B\ne C$, the differences give equal interchanged sides of size at least $|A|=m-1$, by injectivity at any fixed side point. Thus $|B\cap C|\le1$. A singleton intersection would be fixed by each row center, so all centers would be that singleton. For $m\ge3$ the sides are therefore disjoint from one another and from $A$.

If $B=C$ has odd size, each center is in $B$ by parity of fixed points. All but one point of $B$ are then centers preserving $B$. By commutativity and idempotence $B$ is closed. The [subsystem-size calculation](density-equality-nets.md) leaves $m=3,13,133$.

If $B=C$ has even size, all centers lie outside $B$. The $m-1$ corresponding matchings partition the edges on $B$, so all products of distinct $B$ points are in $A$, and $B$ has no internal line. For $m\ge4$ choose three $B$ points and their plane $H$. A row center obtained from a pair preserves the even set $B\cap H$. All edges on that set are colored by exactly $w-1$ centers in $H$, each a perfect matching, where $w=|B\cap H|$ is even and at least four. The [stabilizer table](point-translation-transitivity.md) shows at most two centers at $w=4,6$, and at most three at any even $w$. No such case is possible.
