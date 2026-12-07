# Empty-block reconstruction and the maximal 3-arc

For an admissible 13-direction support $U$, let $E(U)$ denote the 26 direction blocks disjoint from it. Through an exterior direction $y$ pass $2m_y$ of those blocks, where $m_y$ is its number of $U$-secants. The incidence degrees of the directions of $U$ in $E(U)$ are zero.

## Recovering a support from its empty blocks

The map $U\mapsto E(U)$ is injective on the distinct admissible supports. Suppose $E(U)=E(V)$. Every $y\in V\setminus U$ belongs to zero $U$-empty blocks and therefore zero $U$-secants. Each $U$-secant must meet $V$ because it is outside $E(V)$. Its intersection with $V$ consists entirely of points of $U\cap V$, and it contains either one or three of these points.

Consequently $S=U\cap V$ meets every local line of the STS(13) on $U$, and the line through any two points of $S$ is contained in $S$. Every proper closed subset has at most six points: fixing a point outside it sends its members to different third points outside it and different from the fixed point. Every cap in an STS(13) also has at most six points: the 21 pairs of any seven-point cap would have to use the six other points as their thirds, each at most three times. The complementary set $U\setminus S$ is a cap because $S$ meets every line. These two bounds would give $|U|\le12$ for proper $S$. Hence $U=V$.

The empty-block vectors of two distinct supports differ in at least eight coordinates. Over the binary field, if $M$ is the direction incidence matrix and $u$ indicates $U$, then $e_U=\mathbf1+M^\mathsf T u$, since every nonempty block intersection has odd size. As $MM^\mathsf T=12I+J$ and each of $U,V$ has odd size, the intersection size $|E(U)\cap E(V)|$ is even. Their symmetric difference therefore has size divisible by four. It has even incidence at every direction, and every block present must meet at least six other blocks present, one through each of its six points. Injectivity now gives distance at least eight and $|E(U)\cap E(V)|\le22$. If the distance is eight then all points covered by the difference have incidence exactly two: degree four at any point would require an incident block to meet at least eight other blocks. Its eight blocks intersect in the graph $K_8$ with a perfect matching removed.

## When fourteen exterior directions meet no secant

Suppose the [fourteen-hole equality](exterior-secants.md) holds. Write $H$ for the fourteen directions meeting no $U$-secant. Then $Z=U\cup H$ is a maximal 3-arc of the direction design: every block meets $Z$ in zero or three points, and there are 27 points in $Z$. The 117 nonempty intersections form an STS(27). Its triples are the 26 local lines of $U$ and the 91 triples consisting of one $U$-point and a pair from $H$. For each $u\in U$ the seven mixed triples through $u$ pair the fourteen holes; these thirteen matchings give a one-factorization of $K_{14}$. This is the doubling construction of the STS(27) from its distinguished STS(13).

Each of the 39 exterior directions $y$ determines a parallel class of the STS(27): its nine secants of $Z$ partition all 27 points in triples. Exactly two of its triples are pure $U$-lines and seven are mixed. Conversely every parallel class has this composition, since the fourteen holes occur in seven mixed triples. Each of the 117 triples belongs to exactly three of the 39 classes because its direction block has three further points. Two classes share at most one triple because any pair of directions is in exactly one block.

The class conditions have a converse with one finite completion step. Given 39 such classes on a doubled STS(27), adjoin those classes as new points. For every triple form a six-block by including its three classes. This covers all pairs involving an original point, and no pair repeats. Two new points still require a block precisely when their classes have no triple in common. Each class shares a triple with 18 others, leaving a 20-regular graph on the 39 new points with 390 edges. A six-clique decomposition of that graph, using 26 cliques, completes a direction design. The original 13-set remains admissible in any completion.

The [cyclic completion calculation](cyclic-arc-completion.md) realizes all 117 partial blocks in three cases and tests this last condition exactly.

## Other external planes at the fourteen-hole equality

Let $N_j$ count the physical planes missing $z$ whose projected support contains $j$ of the fourteen holes. Always $j\le6$, since the holes form a cap in each local STS(13). Each hole has 260 external projections, each pair 48, and each triple eight: three holes are in no root block, so all eight endpoint choices give different external planes. Summing $(j-1)(j-2)(j-4)$ over the 1,320 external planes gives
\[
12N_5+40N_6=1088+8N_0+2N_3.
\]
Since $P$ itself avoids the holes, at least 28 external planes contain five or six hole directions.

For such a plane $V$, put $s=|V\cap U|$ for its projected support. A hole lies on no $U$-secant, so all lines on two shared directions avoid the hole set. Each of the six local lines through a hole meets $U$ in at most one direction, giving $s\le6$. In the STS(13) on $V$, the number of lines avoiding its $j$ hole directions is $26-6j+\binom j2$, by inclusion-exclusion and the cap property. At least $\binom s2-2l$ of these lines contain two shared points, where $l$ counts lines wholly inside the shared set. A set of six supports at most four full triples (each point has local degree at most two), and five supports at most two (three distinct triples in a linear triple system need at least six points). Therefore $s\le5$ for $j=5$ and $s\le4$ for $j=6$.
