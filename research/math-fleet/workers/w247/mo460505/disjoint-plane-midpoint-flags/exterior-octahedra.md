# Exterior octahedra are exactly the twelve-point Klein-four nets

Fix a physical plane $P$ in a hypothetical 133-point geometry. In the graph on its 120 exterior points, join two exterior points when their Steiner product lies in $P$, and use the product as the edge color. Every subgraph isomorphic to $K_{2,2,2}$ is induced. Its twelve edges use exactly six colors, forming a Pasch in $P$. The six colors and the six exterior vertices form a transversal design $\mathrm{TD}(3,4)$ with the Latin square of the Klein four group. Its intercalate planes therefore have the previously proved [78-point union and three additional diagonal planes](twelve-point-net.md).

Conversely, any noncoplanar copy of this transversal design gives exactly twelve exterior octahedra, one at each intercalate plane. In particular no exterior graph contains $K_{2,2,3}$ as a subgraph. For a fixed Pasch of $P$, the octahedra using its six colors have pairwise disjoint vertex sets.

## The midpoint equations

Take exterior parts $\{a_0,a_1\},\{b_0,b_1\},\{c_0,c_1\}$. Write $p_{ij}=a_i b_j$, $q_{ik}=a_i c_k$, and $r_{jk}=b_j c_k$ for their products, all in $P$. Colors at a common vertex are distinct. Each of the eight exterior triangles generates a plane different from $P$. Its three edge colors belong to both planes and therefore form one physical line. This gives
$$
       p_{ij} q_{ik}=r_{jk}\qquad(i,j,k\in\{0,1\}).
$$

For each local model of $P$, enumerate an ordered list of four distinct points $(p_{i0},p_{i1},q_{i0},q_{i1})$ and compute the four products on the left. Two lists, for $i=0,1$, may be used together exactly when these four outputs agree and the four colors at each of $b_0,b_1,c_0,c_1$ remain distinct.

The three remaining pairs $a_0a_1,b_0b_1,c_0c_1$ might also be edges. If a prescribed extra edge is present, each of its four exterior triangles fixes its color. All four values must agree and the added color must differ from the other colors at either endpoint. By permutation of the three parts it suffices to consider zero, one, two, or three specified extra edges.

## The cubic pencil check

For each line $L$ of $P$, group the six exterior vertices into connected components using only edge colors on $L$. Every such component lies in a physical plane of the pencil through $L$, because a step of color on $L$ keeps the exterior point in the same pencil plane. An edge from the full six-vertex graph between vertices of one component must therefore have color on $L$. The component must embed as an induced, color-preserving subgraph of the [ten-point cubic pencil graph](../plane-complement-matchings/) in one of the two STS(13) models. The verifier tries the two plane types, each of their 26 lines, every assignment of the three color names and every possible image of one exterior vertex. Since each color is a perfect matching, that first image determines the image of the entire connected component. An absent edge in the full six-vertex graph must remain absent from its pencil graph.

| Base model | Specified extra edges | Proper triangle colorings | After checking colors in each component | After actual cubic embeddings |
|---|---:|---:|---:|---:|
| Cyclic | 0 | 34,632 | 14,664 | 312 |
| Cyclic | 1 | 1,248 | 624 | 0 |
| Noncyclic | 0 | 34,320 | 14,832 | 192 |
| Noncyclic | 1 | 432 | 384 | 0 |
| Either | 2 or 3 | 0 | 0 | 0 |

For both models each Pasch supplies exactly 24 of the final labelled colorings. Give its six points labels $A_0,A_1,B_0,B_1,C_0,C_1$. Every final row satisfies
$$
 p_{ij}=C_{i+j},\qquad q_{ik}=B_{i+k},\qquad r_{jk}=A_{j+k},
 \qquad A_j B_k=C_{j+k},
$$
with binary subscripts. The [finite verifier](exterior-octahedra.cjs) checks all four identities and equality with the actual list of Pasch point sets in each model. A successful local row is a necessary coloring; it does not assert an ambient 133-point realization.

## The net and its multiplicity

Place $A_0,A_1,a_0,a_1$ in one class and analogously for $B,C$. Give the interior pair a second coordinate zero and the exterior pair a second coordinate one. The identities above and cancellation on a Steiner line say that the product between two different classes adds their two binary coordinates. These are all sixteen transversal lines of the Klein-four net.

Each of its twelve two-by-two intercalates gives a six-point Pasch and generates a plane. If that plane contained a seventh net point, the sixteen known net lines would force the other six-point cosets and thus all twelve net points into the plane. For example, an additional $A$ point gives both additional $C$ points by its products with the two known $B$ points, then the remaining $A$ point and both additional $B$ points by further products. A single plane containing all twelve net points cannot meet the given $P$ in its six Pasch colors while containing the six exterior vertices. Hence each intercalate plane meets the net in exactly six points. Conversely, in a noncoplanar net its six exterior points at any intercalate plane give all twelve cross-part edges. The enumeration excludes any extra edge. A further line inside one class would give its third class point to an intercalate plane through its first two, again forcing all twelve net points there. Every Pasch on the net is consequently one of its twelve intercalates, because in a transversal design the four lines of a Pasch form a two-by-two intercalate. This proves the twelve-to-one correspondence.

In the displayed coloring the other member $z'$ of the same exterior part as $z$ is determined from either of the other exterior opposite pairs $x,x'$ by
$$
                      z'=x(x'z).
$$
Thus three distinct common neighbors of all four vertices in two complete opposite pairs cannot give a $K_{2,2,3}$. The choices of the third pair that contain one of those three vertices would prescribe the same partner twice. An alternating two-color square in one octahedron uses two complete opposite pairs. It therefore belongs to at most one octahedron at $P$.

For any fixed Pasch of $P$ its six points make three distinguished opposite pairs of colors. Each octahedron using that Pasch has, through each of its vertices, one alternating square for each of two of the three color pairs. Two octahedra with that vertex and that base Pasch would use a common color pair, whose two matchings determine a unique alternating square through the vertex. The square determines the octahedron. This proves disjointness.

There is also a global count. For two physical points $p,q$, let $m_{pq}$ be the number of planes through their line in which they form an opposite pair of a Pasch. Within one such plane there is at most one Pasch having these two opposite points. Its other four vertices make an alternating square of colors $p,q$ in the ten-point pencil graph, whose two perfect matchings have room for only one four-cycle. Each net gives eighteen pairs of intercalate planes with the same opposite pair, six plane pairs at each of its three nonzero differences. Conversely two given intercalate planes and their specified opposite pair supply an alternating exterior square at either plane and hence at most one net. Writing $N$ for the number of noncoplanar nets and $P_0$ for the total number of Pasches gives
$$
 18N\le\sum_{\{p,q\}}\binom{m_{pq}}2
       \le6\sum_{\{p,q\}}m_{pq}=18P_0,
$$
since $m_{pq}\le13$ and a Pasch has three opposite pairs. In particular $N\le P_0$.

Run `node exterior-octahedra.cjs` to recheck the color and pencil census.
