# Every pentahedron with its ten companions uses at least 66 points

Suppose that every noncollinear triple of a 133-point Steiner space generates a 13-point plane. Five planes in a [pentahedron](negative-pasch-triangles.md) force ten additional planes. **Their union has at least 66 distinct physical points.** The [original lower bound and equality classification](../five-root-plane-obstruction/FORCED-TEN-PLANES.md) gave 65 and two possible incidence patterns at equality. The [twenty-star obstruction](pentahedron-star-equality.md) excludes the first. The following finite proof excludes the twenty-triangle pattern in every mixture of the two possible 13-point plane types.

## Four planes suffice

Use the labels of the equality classification. The five initial planes are indexed by $0,1,2,3,4$. A core point is an edge of the complete graph on those five indices. The twenty new points occur in ten pairs, one pair for each triangle of graph edges. The pair labelled $ijk$ belongs to $H(ij),H(ik),H(jk)$ and forms a physical line with the core edge on the other two indices.

It suffices to supply complete Steiner tables on the four companions $H(01),H(02),H(03),H(04)$. For the other eleven planes only their known point sets, their already forced intersection lines and the five original Pasch diagonal lines are used. Each companion has 640 possible labelled tables. In the fixed point coordinates these consist of 96 cyclic and 544 noncyclic tables, obtained by enumerating both rooted STS(13) models and all assignments of their six exterior labels that preserve the declared incidence. [Geometry generator and exact point encoding](pentahedron-equality-geometry.cjs)

First choose the three companions $H(01),H(02),H(03)$. Each contains three of the ten newly attached point pairs. The first introduces three new pairs, the second introduces two, and the third introduces one. The two members of each pair can be renamed independently without changing the specified fifteen-plane incidence. Use these six exchanges only to choose representatives of arbitrary table assignments. There are respectively 80, 160 and 320 choices, giving 4,096,000 triples to test. No group action on a physical space is presumed.

## The 534 contradictions

The [certificate](pentahedron-triangle-equality-traces.json) lists 534 short implications. Each row consists of a seed of three point indices and a list of required physical lines. A sorted triple $(a,b,c)$ is represented by the integer $65^2a+65b+c$; the same positional encoding is used for a seed in its stated order. The checker adds only the prescribed lines of that implication to the forty fixed lines. It closes the seed under known products. In all 534 cases the closure contains a noncollinear triple or four points in one prescribed plane and contains a point outside that plane. A physical realization cannot have all the lines of that implication simultaneously.

For each implication and each of the three companions, collect the table choices supplying its required lines in that companion. Their Cartesian product is forbidden. Checking all entries against the generated 13-point tables leaves exactly **474** triples out of 4,096,000. Its 64 labelled copies under the six independent exchanges give **30,336** triples. Each fixed triple's 64 images are distinct. The proof only needs the fact that every physically realizable triple is among these 30,336.

The 474 representatives include no all-cyclic triple. Classified by the three table types in the chosen order, the numbers are 10 for each of the three possible single noncyclic positions, 48 for each of the three possible pairs of noncyclic positions, and 300 when all three are noncyclic. Mixed options survive the three-companion test, making the fourth companion essential to the argument given here.

## No fourth companion

Return to the 474 normalized triples. Their six point-pair labels are fixed, and all three point pairs of $H(04)$ belong to those six. Check each of its 640 possible tables, for a total of 303,360 candidates. Each three-companion subfamily at the abstract vertex 0 must, after permuting the other four abstract indices, occur in the 30,336-element list. The verifier transports the actual labelled blocks and checks that each permutation preserves all fifteen point sets and all forty compulsory lines.

| Required three-companion subfamilies | Remaining candidates |
|---|---:|
| $H(01),H(02),H(03)$ already tested | 303,360 |
| Also $H(01),H(02),H(04)$ | 52 |
| Also $H(01),H(03),H(04)$ | 0 |

Thus a fourth companion cannot exist in the twenty-triangle layout. Both equality patterns have now been excluded for arbitrary geometries. This gives the 66-point bound for those fifteen planes. The argument imposes a restriction on any pentahedron present in the 133-point problem.

Run `node pentahedron-triangle-equality.cjs` to verify the conditions in each trace, reconstruct the exact complement of their union on all 4,096,000 triples, and repeat the fourth-companion check. The [verifier](pentahedron-triangle-equality.cjs) uses only the candidate tables, the geometry generator and the 15 KB certificate. It does not use a SAT solver or accept a negative search outcome on trust.
