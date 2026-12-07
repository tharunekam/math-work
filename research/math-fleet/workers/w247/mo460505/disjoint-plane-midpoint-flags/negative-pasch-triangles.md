# Negative Pasch triangles, pentahedra and open wedges

At a center $a$, take the [signed graph $G_a$](pasch-neighborhood-caps.md) on its 66 directions. Write $x'$ for the third point of $ax$. For an edge $e,f$, its Pasch supplies a common product $w_{ef}$ of complementary endpoint pairs: if the sign matches $x$ to $y$, then $xy'=x'y=w_{ef}$. A triangle's sign product is independent of the orientations of its three rays.

If $T^-_a$ is the number of negative signed triangles and $\mathcal P$ is the number of unmarked five-plane pentahedra, then
$$
\sum_a T^-_a=10\mathcal P
=2\sum_P \#\{\text{exterior }K_4\text{ at }P\}.
$$
The [exterior-clique argument](../five-root-plane-obstruction/EXTERIOR-CLIQUES.md) proves the last multiplicity and excludes a coplanar Desargues configuration via the Petersen graph.

For the first equality, take three directions $e_i$ in a negative triangle. They do not lie in one root plane: every triangle within a single direction block has positive sign. Choose one endpoint $x_i$ on each direction so that $x_ix_j=x'_ix'_j=w_{ij}$ on all three edges. Exactly two choices work; they differ by reversing all signs. Such a choice exists precisely for a negative sign product. The two endpoint triples generate distinct exterior planes. An endpoint triple cannot be collinear, since its physical line with $a$ would put all three directions in one root plane. No plane on one triple contains $a$, for the same reason. A plane containing both would contain $a$. The three $w_{ij}$ are distinct: each is off its two endpoint directions within their pair block, and any two of those blocks meet only in their common direction. The three products lie in both exterior planes and hence form a physical line.

The ten points $a,x_i,x'_i,w_{ij}$ represent the edges of an abstract $K_5$ on $+,-,1,2,3$: they stand for $+-$, $+i$, $-i$, and $ij$. Each abstract triangle gives a physical line. No $w_{ij}$ can equal an endpoint on the remaining direction, which is outside its pair block. No extra triple can occur on these ten points, since its pairs would require three mutually disjoint edges of $K_5$. The six edges of an abstract four-set form a Pasch, which generates a plane. If this plane contained any of the four remaining edge-points, its triangle lines would supply all ten, contradicting the Petersen obstruction. Thus the other four points form an exterior $K_4$ relative to that plane. This gives the five-plane configuration. Conversely the five-plane configuration has that same ten-point incidence structure. At each of its ten points the three internal physical lines through that point form a negative triangle by the equal products on complementary endpoint choices. The three directions cannot lie in one plane, which would then contain all ten. Their products recover the configuration uniquely.

## Counting open wedges

Let $W_a$ be the [touching-double wedge count](touching-projection-six.md). For exterior planes $P,Q$ meeting along $L$, a wedge is open if its outer two vertices are not joined in the induced cubic graph on the matched points of $P\setminus L$. Denote their total by $O_a$. Exchanging $P,Q$ preserves this condition. A closed wedge belongs to a triangle of that graph. Its three switched directions give a negative triangle of $G_a$: all three pair products are fixed points of $L$, equal for the two endpoint signings. Conversely the exterior planes constructed for a negative triangle carry those three cubic edges. Hence
$$
O_a=W_a-3T^-_a .
$$

Fix the central direction $e$ of a wedge and orient its neighbors by their signs from $e$. For each exterior direction block $U$ missing $e$ set $v_U=|N(e)\cap U|$. Each pair among those vertices supplies a wedge centered at $e$, since their edges to $e$ come from distinct host blocks. It closes exactly when those two vertices form an edge with negative switched sign. Each of the local graphs is a forest or has just one cycle, a positive triangle. Its negative switched edges are a forest. Thus at most $(v_U-1)_+=\max(0,v_U-1)$ of the $\binom{v_U}{2}$ wedges in the block can close.

Let $d_e$ be the physical line's total Pasch count and $g_R$ its count in a plane $R$ on $e$. For any of its three possible centers, $\sum_Uv_U=12d_e$ and $\sum_U\binom{v_U}{2}=\binom{d_e}{2}-\sum_R\binom{g_R}{2}$. For $0\le v\le6$,
$$
3\left[\binom v2-(v-1)_+\right]\ge2\binom v2-v .
$$
Sum over the three centers of every physical line. With $n$ noncyclic planes, the known local counts give $\sum_ed_e=26\cdot2926-20n$ and $\sum_{e,R}\binom{g_R}{2}=39(1463-n)+10n$. It follows that
$$
\sum_a O_a\ge \sum_e(d_e^2-13d_e)-2\{39(1463-n)+10n\}\ge111188 .
$$
The last step minimizes the integer square sum at fixed total and checks all mixtures. This bound is unconditional.

If all planes are cyclic, the 66 degrees at each center are odd with sum $1716$. Their square sum is at least $33(25^2+27^2)$. The same-host correction to the wedge count is $143\cdot9$, so $W_a\ge20196$ and $O_a\ge(2W_a-12\cdot1716)/3\ge6600$. As a cell in this case carries at most six wedges, **at least 3,366 exterior plane pairs at every center share six or more directions**.

If no line-intersecting exterior plane pair has seven or more common directions, a wedged cell has exactly three matched points and has either a single open wedge or three closed wedges. Thus at least $(\sum_aW_a+2\sum_aO_a)/3$ such cells occur. The [earlier global wedge floor](touching-projection-six.md) gives $\sum_a W_a\ge1009470$, forcing **at least 410,616 six-direction cells** under this hypothesis. In the all-cyclic case at least [99 four-neighbor blocks](pasch-neighborhood-caps.md) occur at every center. Each contributes one surplus in the inequality for $3O_a$, so $O_a\ge6633$ and **at least 11,154** six-direction cells occur per center.

The [checker](negative-pasch-triangles.cjs) tests the signed forest assertion for all 729 marked subsets of every rooted local model, then verifies the integer estimates. Its [receipt](negative-pasch-triangles.json) gives the exact bounds.
