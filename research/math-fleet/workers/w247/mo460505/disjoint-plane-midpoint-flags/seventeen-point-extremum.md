# Seventeen-point concentration and the eighteen-point bound

In a hypothetical 133-point Steiner geometry with 13-point planes, every 17-point set containing no whole plane has at most **30** internal lines. Thus the 17-sets with 31 or 32 lines are exactly a whole plane together with four exterior points inducing respectively a diamond (five edges) or a complete graph. Every 18-point set has at most **35** internal lines.

The 17-point calculation uses the actual two possible Steiner systems of order 13. Its [independent checker](seventeen-point-extremum.cjs) reconstructs the ray partitions and the possible point tables from those systems. The 18-point argument uses only incidence counting once the 17-point bound is established.

## The remaining seventeen-point case

The [sixteen-point theorem](sixteen-point-extremum.md) shows that a plane-free 17-set with 31 lines meets every plane in at most eight points. Every point has degree at least five, since its deletion leaves at most 26 lines. A degree-seven root has at most 23 nonroot lines, and a degree-eight root has at most 16, by the [pointed pair-partition calculation](fifteen-point-extremum.md) with 17 marked points. Hence all degrees are five or six. Since the degree sum is 93 there are eight points of degree six and nine of degree five.

Choose one degree-six root. Its six full rays carry two other points each, and its four singleton rays carry one each. The planes through the root partition the pairs of distinct ray labels into complete subgraphs. A block with $f$ full rays and $s$ singletons can contribute at most $g(f,s)$ nonroot lines, where $g$ is found by checking the marked subsets of size at most eight in the two local systems. We need 25 nonroot lines.

To enumerate ray partitions without losing a candidate, assign to a block the integer
$$
 D(f,s)=2\biggl(\binom f2+fs\biggr)-3g(f,s).
$$
Over the whole partition the first term sums to $2(15+24)=78$. Therefore the sum of the deficits is at most three. At most one block contains at least three of the four singleton rays. Its size pair, if present, is one of $(0,3),(0,4),(1,3),(1,4),(2,3)$. Relabel its full and singleton vertices first. Every remaining block has nonnegative deficit. The zero-deficit ordinary blocks involving full rays have types $(2,1)$ and $(3,0)$, covering two incident pairs per participating full ray. Every other ordinary block can switch the incidence parity at at most twice its deficit many full vertices; this follows from the same local table $g$. Thus a residual set of pair edges with $u$ full vertices of odd degree requires remaining deficit at least $u/2$.

The checker partitions all 45 pairs, using that parity bound, and records the orbits under permutations of the six full and four singleton labels. With the large singleton block fixed, it obtains 1,440 labelled partitions with no such block, 3,720 with the specified $(0,3)$, 1,200 with the specified $(0,4)$ and zero in the other three cases. These reduce respectively to one, six and two orbits. The numbers of partitions include all cases where the actual local choices might lose one line from their maxima.

## From rays to point lines

For every block, extract each possible line table from both STS(13) types, allowing every permutation of the full rays, every permutation of the singletons and both endpoint orientations independently within each full ray. Retain just the local sizes compatible with the 25 required lines. Counting incidences at each singleton must give a degree from five to six. The combined degree of the two endpoints on a full ray must be between ten and twelve, including the root line. A first pass groups local tables by these ten incidence counts before assigning individual endpoints. Only three of the nine ray partitions, up to isomorphism, admit such assignments.

On each saturated block with two full rays and one singleton the two nonroot lines match the two endpoint pairs. Swapping the endpoints at individual full rays can normalize these matchings arbitrarily along any forest of such blocks. After this normalization the number of remaining point tables is as follows.

| Orbit size with the singleton block fixed | Admissible assignments of local degree totals | Normalized point tables | Rejected by degree | Rejected by a forced ninth point |
|---:|---:|---:|---:|---:|
| 1,440 | 54 | 1,769,472 | 420 | 1,769,052 |
| 1,080 (one of the two such orbits) | 1 | 16,384 | 0 | 16,384 |
| 360 (the orbit allowing one lost line) | 86 | 3,719,168 | 420 | 3,718,748 |

For the last rejection take an internal line and one more set point. Both lie in a single plane. Repeatedly adjoin the third point of any known line whose other two points are forced into it. Reaching nine marked points contradicts the cap of eight. A prefix of local tables forcing a contradiction rejects every completion of that prefix. The table accounts for all **5,505,024** normalized combinations.

This excludes the plane-free 31-line case. If a complete plane is present, the four exterior points can add five or six lines only through crossing edges. An exterior physical triple would consume three of the six exterior pairs for just one line. The complete plane is unique because the union of two distinct planes has size at least 23. The [previous count](sixteen-point-extremum.md) shows that some 17-set has at least 31 lines, and that a 32-line set occurs precisely when a physical pentahedron occurs.

## Eighteen points

Suppose an 18-set $S$ contains at least 36 lines. With a whole plane, 36 would require every pair of the other five points to be a crossing edge, contrary to the [exclusion of an exterior five-clique](../five-root-plane-obstruction/EXTERIOR-CLIQUES.md). Without a whole plane every 17-point deletion has at most 30 lines. Each line survives 15 deletions, giving $15T\le18\cdot30$. Equality $T=36$ is necessary and each point has degree six.

Write $I$ for the number of internal lines on the $h$ set points in a particular plane. Counting the degrees of those points gives $6h\le3I+(36-I)=36+2I$. The STS(13) maxima $I\le 8,11$ exclude $h=9,10$. For $h=11$ equality would require $I=15$ and all 21 exterior pairs crossing, which includes a five-clique. At $h=12$ the inside and outside bounds total at most $20+\binom62=35$. Hence every plane meets $S$ in at most eight points.

The [pencil density inequality](small-set-line-density.md) now holds with equality, since $36=18^2/9$. Any section containing an internal line and another point is either a six-point Pasch or a seven-point Pasch with the extra line through two opposite vertices and a seventh point. At each of the 36 lines, the remaining 15 points partition into parts of sizes three and four. Thus a line of type A belongs to five six-point Pasch sections, while a line of type B belongs to one such section and three seven-point sections. All lines of a seven-point section have type B.

At a point incident with $b>0$ type B lines there are at most one type A line: each B line meets every A line there in its single Pasch section, which contains only one other line at that point. Thus $b=5$ or 6. The number of pairs of B lines meeting in seven-sections at this point is $2b$. Indeed for $b=5$ all ten pairs do so, and for $b=6$ its six B lines are paired in three six-point Pasch sections, leaving twelve pairs. Let $t_i$ count seven-sections having local degree $i$ at the point. Then $t_1+2t_2+3t_3=3b$ and $t_2+3t_3=2b$. Thus $t_1=3t_3-b$, so every B-bearing point has degree three in some seven-section.

Suppose a point $x$ is incident only with A lines. No seven-section contains it, since every point in a seven-section lies on an internal line. Join two $S$ points in a graph when their product is outside $S$. This graph is 5-regular. For an internal line missing $x$, the section that it generates with $x$ is a Pasch, so exactly one of its three points is joined to $x$ in this graph. The five neighbors of $x$ therefore form a clique: two nonadjacent neighbors would belong to one internal line. Together with $x$ they form an isolated six-vertex clique $C$. Every internal line meets $C$ exactly once, by counting the $6\cdot6=36$ internal-line incidences on $C$.

In a seven-section, a set meeting each internal line in exactly one point meets the four lines of its Pasch in two opposite vertices. They cannot be the opposite pair on the extra line. The set must therefore also contain the extra seventh point. None of its points has local degree three. Consequently no point of $C$ can bear a B line. Since every internal line meets $C$, all lines have type A. Applying the clique argument at every point gives three groups of six with all cross-group pairs covered, a Latin square of order six. Every pair of rows is intercalated in each column, by the Pasch property. Normalize one row as the identity permutation on the symbols. Every row permutation is an involution, and every relative row permutation is also an involution, so these permutations commute. The elementary abelian 2-group they generate acts transitively on the six symbols (the entries in any column run through all symbols). This is impossible, since its orbit sizes are powers of two.

There remains the case in which all 18 points have $b=5$ or 6. Let $d$ count the latter points and let $B$ denote the total number of type B lines. Then $3B=90+d$. Counting B-line incidences in seven-sections gives $5\mid B$, since each seven-section has five lines and each B line three seven-sections. Therefore $15\mid d$, so $d=0$ or 15.

If $d=0$, the six A lines are disjoint and the remaining thirty lines have type B. There are $(5\cdot6+30)/4=15$ six-point Pasch sections. Each can contain at most one of the disjoint A lines because any two lines of a Pasch meet, but the A lines need thirty such incidences. If $d=15$, there is just one A line. Its five Pasch sections partition the exterior fifteen points into five triples. The product of every pair in any such triple lies on the A line. There are $(5+35)/4=10$ six-point Pasch sections in total. Each of the other five is disjoint from the A line: at a point of A every B line through the point has already used its sole Pasch section with A. A disjoint Pasch can take at most one point from each of the five triples, although it needs six points. This excludes the final case and proves $T\le35$.

## A restriction on exact density at any size

The isolated-class argument applies for arbitrary equality in $T=n^2/9$ under the eight-point plane cap. Write $k=n/3$. Every point has degree $k$ and exactly $k-1$ other points with which it forms no internal line. At a line $L$, the $3k-3$ remaining points partition into triples and quadruples, so $L$ has $3j_L$ seven-sections and $k-1-4j_L$ six-point Pasch sections for an integer $j_L\ge0$.

At a point put $J=\sum_{L\ni x}j_L$. Counting local-line incidences in the seven-sections gives $\sum i t_i=3J$. The $\binom k2$ line pairs at the point lie in its six- or seven-sections. The former account for $(k(k-1)-4J)/2$ pairs, so $\sum\binom i2t_i=2J$. As above $t_1=3t_3-J$. Every point on a line with $j_L>0$ therefore has local degree three in some seven-section.

If any one point lies in no seven-section, its $k-1$ nonpartners and the point form an isolated clique of size $k$ in the graph of nonpartners. That class meets each of the $k^2$ internal lines exactly once, since it has $k^2$ internal-line incidences and no pair on an internal line. Its points cannot have local degree three in a seven-section. Thus every line has $j_L=0$, and the entire set is a three-class net. The normalized row maps generate a transitive elementary abelian 2-group of permutations. This action is regular: a permutation fixing one point fixes its whole orbit by commutativity, hence is the identity. Its $k$ elements are exactly the $k$ row maps. After identifying the symbols with this group, the net is addition in an elementary abelian 2-group.

Accordingly, any capped exact-density set either has this explicit three-class group structure or every point occurs as a local degree-three vertex in a seven-section.

## A global second-moment bound

For every eight-capped subset of *any* size $n$, with $r_p$ its internal line degrees, there is also the inequality
$$
 \sum_{p\in S}r_p(r_p-1)\le13n^2-585n+8778.
$$
For a local section $U$ of size $h\le8$, let $A(U)$ count unordered pairs of its internal lines that intersect. The local verifier checks $2A(U)\le(h-2)(h-3)$ in both systems. The maxima of $2A(U)-(h-2)(h-3)$ at sizes zero through eight are $-6,-2,0,0,-2,-4,0,0,-2$. Every intersecting pair of internal lines generates just one plane. Across all 1,463 planes we have $\sum h=143n$ and $\sum h(h-1)=13n(n-1)$. Summing the local bounds gives the displayed inequality. In terms of $T$, Cauchy yields
$$
 \frac{9T^2}{n}-3T\le13n^2-585n+8778.
$$
For example the upper bounds at $n=36,40,45$ improve from $144,177,225$ to $141,172,217$ respectively.

If $T=n^2/9$ and $n=3k$, putting $r_p=k$ gives
$$
 (k-11)(k^2-29k+266)\le0.
$$
The quadratic factor is positive, so $k\le11$. At all $k$, quadruple-counting the lines of the six-point Pasch sections shows $4\mid k^2(k-1)$: each of the $k^2$ internal lines is on $k-1-4j_L$ such sections. This excludes $k=3,7,11$. The previous 15-point argument and the 18-point proof above exclude $k=5,6$. Thus the only possible **positive** exact-density sizes are
$$
                    n\in\{3,6,12,24,27,30\}.
$$
This is a list of necessary sizes. In particular, any such 27- or 30-point set must use the seven-point sections at every point, since the three-class group alternative requires $k$ to be a power of two.

Run `node seventeen-point-extremum.cjs` to reproduce the finite part from the existing local STS(13) tables.
