# A 15-point set without a complete plane contains at most 23 lines

In the proposed 133-point geometry, the exact maximum number of lines on fifteen points **containing no complete 13-point plane** is **23**. Thus every 15-point set with at least 24 lines contains a complete plane and has either 26 or 27 lines. The unrestricted maximum 27 and its equality case are in the [density theorem](small-set-line-density.md). In particular the fifteen pentahedron diagonal products contain at most 23 lines.

The previous result reduces the upper bound to excluding a 15-set $S$ with 24 lines and at most eight points in every plane. For a point $x\in S$ write $r$ for its number of internal lines. There are $r$ full directions at $x$, contributing two other set points apiece, and $14-2r$ singleton directions contributing one apiece. In each physical plane at $x$, let $f,s$ be the numbers of its selected full and singleton directions. Its $1+2f+s$ set points number at most eight. Let $g(f,s)$ be the maximum possible number of its internal lines missing $x$, determined by the two known STS(13) types.

Every internal line missing $x$ contributes in just one plane through $x$. Each pair of distinct selected directions lies in one such plane. Consequently the direction sets of these planes partition all pairs of the selected directions into cliques. A clique of type $(f,s)$ contributes at most $g(f,s)$ lines beyond the $r$ root lines. This gives an upper bound even when the cliques do not extend to a full residual design.

## The pointed finite check

The [verifier](fifteen-point-extremum.cjs) computes $g$ from all subsets of size at most eight in both plane models. It then maximizes the sum of $g$ over partitions of the pairs. To reproduce the recurrence, distinguish a full direction and partition its other direction labels into groups according to their common plane with the distinguished direction. Labels of each type can be permuted, so it suffices to keep one first partition for each list of pairs (number of other full labels, number of singleton labels). Remove all pairs already assigned in these groups. For any remaining allowed-pair graph, select one vertex and partition its neighbors into cliques. Each clique together with this vertex is one physical block. Remove its pairs and recurse on the remaining graph. The empty graph has total zero. Two-label cliques are allowed. Memoization uses only the remaining pairs and never identifies distinct pair graphs.

| Degree at $x$ | Singleton rays | Maximum additional lines in this relaxation |
|---:|---:|---:|
| 5 | 4 | 20 |
| 6 | 2 | 16 |
| 7 | 0 | 14 |

Thus a putative 24-line set has degree at most five everywhere. Since its point degrees sum to 72, there is a point $x$ of degree five. It needs nineteen lines beyond its five root lines. For any distinguished full direction the only first partitions attaining at least nineteen are the following. A pair $(a,b)$ below omits the distinguished full direction itself.

| Multiset of groups through the distinguished full direction | Maximum |
|---|---:|
| four $(1,1)$ | 20 |
| $(0,2)$, two $(1,1)$, $(2,0)$ | 20 |
| two $(0,1)$, two $(1,1)$, $(2,0)$ | 19 |

The check runs through 54 first-partition types and 22,468 remaining pair graphs in the degree-five case.

## The forced arrangement at a degree-five point

Each full direction lies on at most one three-full-direction block. Thus the five full directions, regarded as vertices, admit at most one such triple. If there were none, each of the ten pairs in $K_5$ would share a block with one singleton, and each vertex would see each singleton exactly once. A matching cannot cover all five vertices, so these four singleton colors cannot supply such an edge coloring.

Let $U$ be the unique triple of full directions. Its block contains no singleton. Write $v,w$ for the remaining two full directions. The seven other pairs of full directions each have one singleton color; these are the seven edges of $K_5$ outside the triangle on $U$. Let $k$ be the color of $vw$. At each of $v,w$, the three edges to $U$ have the three remaining colors $a,b,c$, each once. At each vertex of $U$ the two colors on its edges to $v,w$ differ. Relative to the row of colors at $v$, the row at $w$ is therefore a derangement of three colors. The three vertices of $U$ have missing-color pairs $\{k,a\},\{k,b\},\{k,c\}$, each once.

A line missing $x$ uses at most one endpoint on any ray. The three-full block contributes at most two such lines. Each of the seven two-full, one-singleton blocks contributes at most two, for at most sixteen from these eight blocks. When a two-full, one-singleton block contributes two, both pass through its singleton point, and each endpoint on either full ray occurs once. Each of the three vertices of $U$ can contribute one additional transversal line through its two missing singleton colors and one endpoint of that full ray. Write $b'$ for the number of such lines. Finally the four singleton directions support at most one further line. Two distinct triples of four directions would share a pair and hence would have to be in the same rooted plane; four singleton points contain at most one line. Write $s'$ for this last count.

If $s'=1$, then $b'\ge2$ is necessary to reach nineteen. The singleton-only line must use $a,b,c$: the color $k$ is already paired with at least two of those colors in full-ray blocks. For each of the $b'$ colors joined to $k$, the two relevant two-full blocks would give four incidences when full, and its other two lines would give degree six. Each of these colors requires the loss of a line in one of its own two-full blocks. But the permissible loss from sixteen is only $b'+1-3=b'-2$, too small. Thus $s'=0$, $b'=3$, and all sixteen earlier positions are occupied.

All four singleton points now have degree five. Those of colors $a,b,c$ occur in two saturated two-full blocks and their line with $k$; color $k$ occurs in the saturated $vw$ block and on those three lines. Each endpoint on $v$ or $w$ likewise has its root line and one line in each of four saturated two-full blocks. For each direction in $U$, the two endpoints together have nine incidences: two on their root line, four in the two saturated pair blocks, two in the three-full block, and one in the line through the missing colors. Since no degree exceeds five, its endpoints have degrees four and five.

It follows that globally three points have degree four and twelve have degree five. At **every** degree-five root, the three degree-four points are on full rays, so each is joined to the root by an internal line. But a degree-four point has just eight neighbors on its four internal lines, whereas all twelve degree-five points would need to be its neighbors. This excludes 24.

## Realizing 23

Choose a Pasch in any physical plane $H$. Choose one of its four lines $L$. Its three off-line Pasch points are noncollinear, and their three pair products are precisely $L$. Take another plane $P$ on $L$, delete one point of $P\setminus L$, and adjoin those three points of $H$. The twelve retained points of $P$ contain twenty lines. The three exterior pairs give three more, and there are no further lines. Any other plane meets the retained part of $P$ in at most three points and can contain at most three added points, so the 15-set has no complete plane.

Run `node fifteen-point-extremum.cjs` for the finite counts. The bound and the construction apply without an automorphism assumption.
