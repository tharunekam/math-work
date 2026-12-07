# Twenty-one point involutions suffice for transitivity

Every set of 21 distinct point involutions generates a transitive subgroup in the proposed 133-point geometry. If the chosen centers include an entire physical line, this subgroup is the full alternating group on the 133 points. These conclusions strengthen the [24-center threshold](point-translation-transitivity.md). The same argument also extends the [exact internal-line density classification](density-equality-nets.md) from an eight-point to a **nine-point** plane cap.

## An exact incidence identity

For a set $S$ of $n$ points let $T$ be its number of internal lines, and let $r_p$ count those through $p$. For a plane $H$, use $U=S\cap H$, $h=|U|$, $T_U$ and $r^U_p$ for the corresponding local data. Then
$$
 \sum_{p\in S}r_p^2-nT
 =\sum_H\Big(\sum_{p\in U}(r^U_p)^2-hT_U\Big).
$$
At an internal line $L$ sum $\sum_{p\in L}r^U_p-h$ over the thirteen planes on $L$. In the first term the line itself is counted thirteen times at each of three points, while every other internal line meeting it occurs in one plane. The second term counts the three line points thirteen times and every other point once. The result is $\sum_{p\in L}r_p-n$. Now sum over the internal lines.

For the two STS(13) models, the maxima of the local summand at sizes $0$ through $13$ agree:
$$
       0,0,0,0,0,0,0,0,-2,-2,1,20,60,130.
$$
The [verifier](twenty-one-translations.cjs) checks every subset. The positive value at size ten requires eleven internal lines. Hence with a plane cap of nine we still have $\sum r_p^2\le nT$ and $T\le n^2/9$. Equality forces every local summand to vanish. No plane then has eight or nine set points, so the earlier equality classification applies in full.

## Consequences of an invariant even set

Suppose 21 centers $A$ preserve a nonempty proper even set. The [local stabilizer argument](point-translation-transitivity.md) gives every center internal degree at least $21-14=7$, meaning each misses at most six of the other centers. Choose a plane $P$ of largest trace, with $U=P\cap A$ and $Y=A\setminus P$. We have $T\ge49$. If $|U|\le9$, this is exact density and would require a three-class net of order seven, already excluded. Thus $h=|U|\ge10$.

Let $G$ be the graph on $Y$ in which $x,y$ are joined when $xy\in U$. It is a subgraph of the exterior graph at $P$. There is no five-clique. If $G$ contains a $K_{2,2,2}$ then no extra edge on those six points can belong to $G$, since the [ambient octahedron is induced](exterior-octahedra.md); $K_{2,2,3}$ is impossible. Thus any six vertices have at most twelve edges. With thirteen edges at most two pairs would be missing: disjoint missing pairs fit into three disjoint two-point parts and give an octahedron with an extra edge, while intersecting missing pairs leave a five-clique. Repeated vertex deletions give the edge bounds 16, 21 and 27 on seven, eight and nine vertices. On ten vertices the eight-point bound gives at most $\lfloor21\binom{10}2/\binom82\rfloor=33$.

If $h=13$, the eight exterior points have minimum $G$-degree at least seven, since each misses at most six of the thirteen plane colors. This gives a five-clique. If $h=12$, the nine exterior points have minimum degree six, and hence exactly 27 edges and degree six everywhere. Each exterior point has used its entire six misses on plane colors. Every other exterior pair is therefore on an internal line; if its product is not in $U$, that product is a third point of $Y$. The complement of $G$ is 2-regular, all its edges on physical triples, hence it consists of three disjoint triangles. Its complement contains $K_{2,2,3}$.

## An eleven-point trace

Here $|Y|=10$, $T_U=15$, and the root degrees within $U$ are four at ten points and five at the product of the two omitted points of $P$. Write $e$ for the number of edges of $G$ and $s$ for the number of physical lines wholly in $Y$. Every point of $U$ has total degree at least seven, so $e\ge10(7-4)+(7-5)=32$. The graph bound gives $e\le33$. The ten exterior degrees give $2e+3s\ge70$, and the exterior pairs give $e+3s\le45$. Therefore $2\le s\le4$.

For an edge of $G$ colored $u\in U$, the number of common neighbors of its endpoints is at most $r_u^U$. Indeed the three colors of an exterior triangle lie on a physical line: the three exterior points and their pair products lie in one plane, distinct from $P$, and the products are distinct. Given a particular line through $u$, all such triangles through the edge belong to one ten-point cubic pencil, and in either local system an edge of that pencil occurs in at most one triangle. The verifier checks this last local fact independently. Thus an edge can have at most five common neighbors, and two edges through the same vertex cannot both have five: they would both need the single color of local degree five.

The finite search first selects the $s$ exterior physical triples. They are pairwise edge-disjoint in the complement of $G$. If a vertex is on $r$ such triples, at most $2-r$ *additional* missing edges can touch it, since its total internal degree is $9-\deg_{\overline G}(x)+r\ge7$. The verifier adds all allowed missing edges until their number is 12 or 13 and checks the preceding subgraph and common-neighbor restrictions. Up to assigning consecutive labels to new vertices as they first appear, 225,033 marked graphs are inspected. All 5,976 passing this stage have $e=32$ and $s=2$. This forces $T=15+32+2=49$ and all 21 degrees to equal seven. In particular the one plane color of local degree five supplies just two exterior edges. At most two edges can therefore have five common neighbors. This leaves 5,040 constructions and ten isomorphism classes of marked exterior graphs.

For each of these ten graphs, both local models and all 78 omitted pairs are used to assign actual $U$ colors to the edges. Incident edges cannot share a color. A color $u$ is used at most $7-r_u^U$ times. On a triangle two assigned colors prescribe the third; two triangles sharing an edge must have different physical color lines. All 1,560 searches fail, traversing 642,084 nodes in total, with a largest search of 1,680 nodes. Hence no eleven-point trace occurs.

## A ten-point trace

At most three planes have ten-point traces on this 21-set. For $k$ such planes, with point multiplicities $d_p$, their pairwise intersections have at most three points, giving
$$
 100k^2/21\le\sum_p d_p^2\le10k+3k(k-1).
$$
The exact incidence identity therefore gives $\sum_p r_p(r_p-7)\le3$: only a ten-point trace can have positive summand, and its contribution is at most one. Any point of degree at least eight contributes at least eight, so every degree equals seven and $T=49$.

At the chosen ten-point plane, let $I=T_U$. The degrees give $e=70-3I$ and the total line count gives $s=2I-21$. Since $s\ge0$ and $I\le11$, we must have $I=11$, $e=37$ and $s=1$. The ten-point subset omits three independent points; their three pair products have local degree four and the other seven colors degree three. Thus at most three incident edges, and at most $3(7-4)=9$ edges altogether, can have four common neighbors. No edge can have five.

The single exterior physical triple has three vertices of $G$-degree six. The other eight have degree seven. In the complement, the three triple vertices each need two more neighbors among the eight. First list the binary $3\times8$ incidence matrices up to permutations of the eight columns, each row having two ones. This gives sixteen matrices. For a column of sum $d$ its vertex requires $3-d$ further complement edges among the eight vertices. Enumerating those simple graphs gives 21,219 possibilities. None passes the common-neighbor and forbidden-subgraph tests. This excludes the last trace.

Every nontransitive action on this odd ground set has a nonempty proper invariant even side, so transitivity follows. If the centers contain a whole physical line, the earlier [line-supported three-cycle word](../plane-complement-matchings/) belongs to their subgroup. In an imprimitive action that three-cycle would fix every block setwise (a moved block would contribute at least seven moved points), so its three centers would share a block. The [two-center bound on stable sets of size seven or nineteen](point-translation-transitivity.md) excludes that possibility. The action is primitive. The conjugates of this three-cycle have connected supports, since their hypergraph components give an invariant block partition. Their three-cycles generate the alternating group on all 133 vertices. Each generating point involution is even, proving that the generated group is exactly $A_{133}$.

Run `node twenty-one-translations.cjs` for the complete finite part. It imports only the archived local plane models and uses exhaustive graph generation; the displayed cases do not require an automorphism of the unknown 133-point system.
