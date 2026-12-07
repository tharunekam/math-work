# Sixteen-point sets with at least 27 lines contain a complete plane

A set of sixteen points in the proposed 133-point geometry has at most **29** internal lines. It has 29 precisely when it consists of a complete 13-point plane and three exterior points whose three pair products lie on that plane. These exterior points together with their three products form a Pasch in another plane.

If a 16-point set contains no complete plane, it has at most **26** lines. Thus in the whole geometry the values 27 and 28 can occur only for sets containing a complete plane. The argument combines the [exterior octahedron theorem](exterior-octahedra.md) with a [finite rooted calculation](sixteen-point-extremum.cjs).

## A plane containing at least nine set points

For a plane with $h$ set points, at most $\binom{16-h}{2}$ further lines can occur. The STS(13) internal maxima at $h=9,10,11,12,13$ are $8,11,15,20,26$. At $h=10,11,12$ the totals are therefore at most 26, 25 and 26 respectively.

If $h=9$, suppose the seven exterior points give at least nineteen further lines. If all nineteen meet the plane, the exterior graph on the seven vertices has at most two missing edges. It contains $K_{2,2,3}$: disjoint missing pairs can form the two parts of size two, and missing pairs sharing an endpoint fit into the part of size three. If a further line is wholly exterior, it consumes three exterior pairs. The remaining eighteen lines must use all eighteen other pairs as crossing edges. This also contains $K_{2,2,3}$ by putting the exterior triple in the size-three part. Two wholly exterior lines would already use more than the twenty-one available pairs. These alternatives contradict the exterior octahedron theorem. Thus $h=9$ gives at most $8+18=26$.

If $h=13$, the other three points give at most three more lines. Equality requires their three products in the plane. Those products are distinct and collinear, since the exterior triple generates a different plane. Conversely the three off-line vertices of any Pasch give equality at each other plane containing the Pasch line.

## A root of degree six

It remains to consider sixteen points $S$ with every plane intersection of size at most eight. Their [density bound](small-set-line-density.md) gives at most $\lfloor256/9\rfloor=28$ lines. Suppose the total is 27 or 28. Some point has internal degree at least six by incidence counting. The [rooted pair-partition check](fifteen-point-extremum.md) bounds the possible additional lines beyond a degree-seven point by sixteen, so the maximum degree is six. At a degree-six root there are six full rays (two other set points) and three singleton rays.

The projected blocks through the root partition all pairs of ray labels. As before, distinguish any one full ray and list the numbers of other full and singleton labels in the parts at that ray. The following exhaust the four patterns allowing the required twenty-one or more nonroot lines.

| Ray type | Other labels in its groups | Maximum nonroot lines |
|---|---|---:|
| A | three $(1,1)$ and one $(2,0)$ | 23 |
| B | three $(1,1)$ and two $(1,0)$ | 21 |
| C | two $(1,1)$, one $(1,0)$, one $(2,0)$, one $(0,1)$ | 21 |
| D | one $(1,1)$, two $(2,0)$, one $(0,2)$ | 21 |

Use the six full rays as vertices. A block with three full rays is a triangle using three pairs, and contains no singleton. Other full pairs either carry one singleton color or form a bare pair; the edges of each color form a matching. If $a,b,c,d$ count the four vertex types, then $a+b+c+d=6$. The numbers of triple blocks and colored pairs are
$$
    t=2+(d-b)/3,\qquad e=9-c/2-d.
$$
Each triple block and colored pair contributes at most two nonroot lines. Each D vertex can contribute one additional line through two singleton points. Those pairs are distinct, so $d\le3$. A physical line on the three singleton points is possible only if $d=0$. Consequently
$$
  21\le2t+2e+d+\mathbf{1}_{d=0}
     =22-c-(d+2b)/3+\mathbf{1}_{d=0}.
$$
Integrality restricts $(b,c,d)$ to $(0,0,0)$, $(3,0,0)$, $(0,2,0)$, $(1,0,1)$, or $(0,0,3)$.

The two cases with $d=0$ and some B or C have respectively nine or eight colored pairs. All the maxima, including the singleton-only line, are required. Among three singleton colors some color occurs on three pair blocks, each giving two lines through that point. The additional singleton-only line would give a seventh. With $b=d=1$, eight colored pairs must be saturated; the three color multiplicities are $3,3,2$. The D vertex needs a line using two singleton colors, one already of degree six. These cases are impossible.

## Reconstructing the candidate point tables

In the all-A case there are two disjoint triple blocks. The other nine pairs make a properly three-edge-colored $K_{3,3}$. This coloring is a Latin square of order three, unique up to relabeling rows, columns and colors. The line on all three singleton points cannot be present. Every color would otherwise exceed degree six unless at least one line were lost in each of its three separate collections of pair blocks; at most two lines may be lost. With 28 total lines all pair and triple blocks are saturated. With 27, one line is missing from one triple block or one colored pair. Symmetries of the order-three Latin square exchange the two triple blocks and act transitively on its colored pairs.

In the remaining case there are three A and three D full rays. The three triple blocks intersect in three different D vertices; each also contains one A vertex. The six colored pairs are a triangle on the A vertices and a matching from them to the three D vertices. Each color occurs on two of these edges. At an A vertex the matching takes the color missing from its two triangle edges. Each D vertex needs the line through its other two singleton colors. All these blocks are saturated, giving 27 lines.

For a saturated colored pair, its two transversal lines match the two endpoints of one full ray to those of the other, independently of whether the labels agree or are exchanged. Label swaps can normalize the matchings to the identity on a spanning tree of saturated pairs. When a pair is deficient, take the tree in the remaining connected graph and allow all four endpoint choices on the deficient pair. A saturated three-full block has two transversal triples among its eight possible endpoint choices. Distinct triples can agree on at most one endpoint. The verifier allows every such pair. For each D vertex it also allows either endpoint for the line with two singletons. This is an exhaustive superset of the physically possible partial systems, so ruling out all candidates suffices.

| Total lines | Template | Labelled candidates after the tree normalization | Degree over six | Forced plane with at least nine set points |
|---:|---|---:|---:|---:|
| 27 | All A, one deficient triple | 2,048 | 0 | 2,048 |
| 27 | All A, one deficient pair | 8,192 | 0 | 8,192 |
| 27 | Three A and three D | 65,536 | 3,072 | 62,464 |
| 28 | All A, saturated | 4,096 | 0 | 4,096 |

For each remaining candidate choose an internal line and one of the other marked points. They determine a unique plane, and every product of two points already in that plane remains in it. The checker tries these seeds and closes them under the candidate lines. Every candidate of acceptable degree has a single seed forcing at least nine of the sixteen points, contradicting the assumption. No line outside the candidate is needed.

Run `node sixteen-point-extremum.cjs` to regenerate the ray bounds, reconstruct all four point-table collections and find the impossible seed in each.

## A seventeen-point test for a pentahedron

If a 17-point set has $T$ internal lines and contains no whole plane, deleting each point in turn yields $14T\le17\cdot26$. Every internal line survives fourteen deletions. Thus $T\le31$. If the set contains a whole plane, that plane is unique, since two distinct planes have union of at least 23 points. Its four exterior points contribute at most six further lines, and equality holds exactly for an exterior $K_4$. The [exterior clique theorem](../five-root-plane-obstruction/EXTERIOR-CLIQUES.md) identifies these with marked pentahedra. It follows that the number of 17-sets carrying 32 internal lines is exactly five times the number of pentahedra.

The maximum is always at least 31. In all exterior graphs together the number of triangles is 48 times the total number of physical Pasches. Each Pasch in its own plane has four choices of a line, and its three remaining vertices form an exterior triangle at each of the twelve other planes on that line. Conversely the three products of any exterior triangle make a line and recover that Pasch, its own plane and the marked line. Each plane contributes at least eight Pasches. Thus the triangle-edge incidences number at least $3\cdot48\cdot8\cdot1463$, exceeding the $780\cdot1463$ exterior graph edges counted with their base planes. Some edge belongs to two triangles. Their four vertices and the base plane carry at least $26+5=31$ lines. The global maximum at seventeen points is therefore **32 if a pentahedron occurs, and 31 otherwise**.

## Lines contributed by seven or eight exterior points

For a fixed complete plane and a set of $r$ exterior points, let $e$ count pairs whose product lies on the plane and let $s$ count lines entirely in the exterior set. Each of these $s$ lines consumes three distinct missing edges of the exterior graph. Put $m=\binom r2-e$, so $3s\le m$.

At $r=7$ one has $e+s\le17$. In fact, a value of at least 18 would force $m\le4$. If $m\le2$, the seven vertices contain $K_{2,2,3}$. With $m=3$, either the missing edges form a matching, again fitting inside two parts of size two and a part of size three, or deleting a common endpoint of two missing edges leaves six points with at most one missing edge. The latter contain an octahedron with an extra edge, which is impossible. With $m=4$ an exterior line is required. Its three missing edges form a triangle. If the fourth missing edge touches the triangle, delete the point they share to obtain six vertices with just one missing edge. Otherwise the triangle and the disjoint edge fit in a partition of sizes $3,2,2$. This proves the bound.

At $r=8$ one has $e+s\le22$. Deleting each point in turn and applying the preceding inequality gives $6e+5s\le136$. Together with $e+3s\le28$, a value of $e+s\ge23$ would force $e=21$, $s=2$ and equality in every deletion. Each vertex then loses exactly six lines on deletion. The seven missing edges consist of the two exterior triples' edges and one uncovered pair. For any vertex let $j$ count exterior triples through it and $u$ indicate membership in the uncovered pair. It lies on $7-2j-u+j=6$ of the counted lines, so $j+u=1$. The two triples and the uncovered pair are disjoint. Their complement is $K_{3,3,2}$, which contains the forbidden $K_{2,2,3}$.

Consequently a 16-set meeting a plane in exactly nine points has at most $8+17=25$ lines. A 17-set meeting a plane in exactly nine points has at most $8+22=30$. In the absence of a complete plane, any 17-set attaining 31 lines must therefore meet every plane in at most eight points: the bounds at ten, eleven and twelve points are respectively $11+17$, $15+15$ and $20+10$.

The high-incidence 16-sets can also be counted without reconstruction. Write $P_0$ for the number of Pasches in the 1,463 planes and $F=48P_0$ for the sum of the exterior triangle counts. Every 16-set with at least 27 lines has a unique full plane. The numbers of 16-sets with 29, 28 and 27 lines are respectively
$$
 F,\qquad 9360\cdot1463-3F,\qquad 75440\cdot1463+3F.
$$
At one plane the exterior graph is 13-regular on 120 vertices, with 780 edges. The two-edge exterior triples number $120\binom{13}2$ minus three times the triangle count. To count exterior triples carrying exactly one edge, count the $780\cdot118$ choices of an edge and another point, subtract twice the two-edge triples and three times the triangles. The $2,120$ wholly exterior physical lines at each plane also give 27 internal lines and have zero exterior graph edges. These cases exhaust the count.
