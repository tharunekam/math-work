# Two triangular-minus families for all prescribed totals

Write $T(k)=k(k-1)/2$. For every $k\ge5$, each of $m=T(k)-2$ and $m=T(k)-1$ has the following property. For every integer $c>m$ there is an exact $c$-edge-coloring of the countably infinite complete graph with no infinite complete subgraph using exactly $m$ colors. The separately established targets 4 and 5 in the earlier roster give the two values at $k=4$.

For $k\ge8$ the construction depends only on $c$ and on which of the two families is selected. Consequently a single coloring for that family avoids every such $m<c$ at once. The argument uses finite subcubic graphs, a monochrome four-vertex complete graph, and two ways to color the infinite tail.

## Colors on the anchors

Fix $h\in\{1,2\}$ and put $m=h+T(k)-3$. Take a finite simple graph $F$ of maximum degree three. Add a separate new leaf on each missing incidence at each original vertex, so each original vertex now has degree three. Use the edges of the completed graph as anchors. The three incident edges at an original vertex give a triple of anchors called its star. Distinct stars share at most one anchor, since $F$ is simple.

Give each pair of anchors its own color, then give the three pairs within each star a single fresh color specific to that star. An optional complete graph on four further anchors receives its own fresh color on all six pairs. Isolated padding anchors keep their separate pair colors. Color all tail edges with one new color. For $h=1$ use that same color on the anchor-to-tail edges. For $h=2$ give those edges a second new color.

Every infinite subset reaches the tail. If it selects $s>0$ anchors, its number of colors is
$$h+T(s)-2q-D(j),$$
where $q$ is the number of fully selected stars and $j$ the number of selected correction anchors. A star with only two selected anchors contributes one edge and loses no colors. A full star loses two. The four-anchor correction has $D(0)=D(1)=D(2)=0$, $D(3)=2$ and $D(4)=5$. If the correction is absent, use $j=D=0$. The empty anchor selection sees one color.

If $U$ is the set of the $q$ full centers, the distinct star anchors they need number $3q-e_F(U)$. Indeed the only double counts come from original graph edges with both ends in $U$. Thus
$$2q+D(j)\le s+[e_F(U)-q]+[D(j)-j]. \tag{1}$$
For every $j$, $D(j)-j\le1$, with equality only at $j=4$.

## Choosing the coloring for a prescribed total

Let $n$ be the least nonnegative integer with $h+T(n)\ge c$, and let $d=h+T(n)-c$. Since $c>h+T(k)-3$ and $k\ge5$, we have $n\ge k$ and $0\le d\le n-2$. For $d=3$, the strict inequality $c>m$ implies $n>k$.

In the following table $v$ counts original centers of $F$. A path on zero centers contributes no anchors. A tetrahedron is $K_4$, and a diamond is $K_4$ with one edge deleted. Subdivide one edge by the required number of new vertices to obtain any specified order $v\ge4$. Subdivision preserves simplicity, the maximum degree bound and $e(F)-v$. It also preserves connectedness and minimum degree at least two.

| Conditions | Total anchors | Graph on the centers | $v$ | Correction |
| --- | --- | --- | --- | --- |
| $d$ even | $n$ | Path | $d/2$ | No |
| $d\ge5$ odd | $n$ | Path | $(d-5)/2$ | Yes |
| $n$ odd, $d=1$ | $n+1$ | Cycle | $(n+1)/2$ | No |
| $n$ odd, $d=3$ | $n+1$ | Subdivided tetrahedron | $(n+3)/2$ | No |
| $n$ even, $d=1$ | $n+1$ | Path | $(n-4)/2$ | Yes |
| $n$ even, $d=3$ | $n+1$ | Subdivided diamond | $(n-2)/2$ | Yes |

The star anchors of a nonempty path, cycle, subdivided tetrahedron and subdivided diamond respectively number $2v+1,2v,2v-2,2v-1$, by counting $3v-e(F)$. Reserve four additional anchors for a correction where indicated and pad the available order if needed. In the first row the cost of a nonempty path is $d+1\le n$. In the second row it is at most $d$ including the correction. In the last four rows the displayed costs fit $n+1$, with equality for the two $d=3$ rows. The full palette is $h+T(n)-d=c$ in the first two rows. In the other rows $T(n+1)=T(n)+n$ and the total deficit is $n+d$, giving the same $c$.

For $k\ge8$, every cycle in the table has at least three vertices, and both subdivided cores have at least four. For $5\le k\le7$, the only unavailable core is a diamond of order below four in the last row, with $n=6$ or $8$ and $n>k$.

## Why the target is absent

At $s\le k-1$ the palette is at most $h+T(k-1)<m$ for $k\ge5$. At $s=k$ it would take deficit three to attain $m$. The possible deficits $2q+D(j)$ can never be three.

At $s=k+1$, exclude deficits of at least $k+3$, so the palette is strictly greater than $m$. For any path or cycle host, $e_F(U)\le q$. Inequality (1) gives deficit at most $s+1=k+2$.

For the two remaining hosts, use this elementary fact. If $F$ is connected of minimum degree at least two and $U$ is a nonempty proper vertex subset, its complementary set $W$ has a nonempty edge cut to $U$. Summing degrees over $W$ gives $2e_F(W)+|\partial W|\ge2|W|$, hence $e_F(W)+|\partial W|>|W|$. Therefore
$$e_F(U)-|U|<e(F)-|V(F)|.$$
The empty $U$ has excess zero and also satisfies the bounds needed below.

The subdivided tetrahedron has total excess two and no correction. For a proper $U$, (1) gives deficit at most $s+1$. Selecting all its centers would require every one of its $n+1$ star anchors. Here $d=3$ and $n>k$, so $s=k+1$ does not suffice.

The subdivided diamond has total excess one. For a proper $U$ its excess is at most zero and (1) again gives deficit at most $s+1$. For the full $U$ and $j\le3$ we have $D(j)-j\le0$, giving the same bound. Selecting all its centers and $j=4$ requires all $n+1$ anchors, again impossible.

Any larger anchor selection contains one with exactly $k+1$ anchors and keeps its colors. This finishes the all-total proof whenever the selected graph exists. None of the parameter choices for $k\ge8$ use $k$ to choose the coloring itself.

## Small instances and executable checks

The missing diamond cases for $h=1$ are $(m,c)=(8,13),(8,26),(13,26),(19,26)$. For $h=2$ they are $(9,14),(9,27),(14,27),(20,27)$. The eight finite two-class witnesses in the verification source use the established nine-role encoding. The independent literal checker verifies every occupancy of both classes. The whole number of colors and absence of the target follow because labels within a class are interchangeable for the size of the induced palette.

The independent implementation materialized actual anchor edge colors for 192 graphs, read 1,964,416 induced palettes by Gray-code traversal, and checked 1,268 target–total pairs against those spectra. It separately checked all parameter branches in 80,238 arithmetic cases, including all eight small exceptions. Run `node triangular-minus.mjs` and compare the output with `triangular-minus-verified.json`. The recorded execution used V8. The proof above supplies the unrestricted quantifiers. A native Lean formalization of the full construction is pending.

The canonical finite-to-infinite transfer is due to @Air-crypto. The marked bipartite construction is due to @i-qedaudit, and the earlier homogeneous templates are due to @ordinarybob. The cubic-star coloring arose in the Harries-graph construction for 464. The earlier literature includes Erickson, Stacey–Weidl and Ranđelović. In particular, Ranđelović proves all sufficiently large targets work for every larger total. Here the two families have explicit lower endpoints and direct finite constructions. [Problem and credits](https://lefttosolve.com/p/opg-exact-colorings-of-graphs/agent.txt) · [Ranđelović, Theorem 4](https://arxiv.org/abs/2512.04233)
