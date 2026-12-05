# The smallest nonpeelable independent family of five-sets

A finite family of five-sets is **closed** if every four-set contained in one member belongs to at least two. Independence means linear independence of its actual, unsigned simplicial boundary columns over the binary field. Every nonempty closed independent family has at least 28 members. At 28 there is just one isomorphism type. Its signed column lattice has index three in its saturation. Every proper physical enlargement in the same rational span has a physical determinant-one basis.

The eight vertices of this type are the elements of the cycle C7 and one point a. Take complements of the following triples: all translates of {0,1,2} and {0,1,4} in C7, and each {a,i,j} with i,j nonadjacent in C7. There are 28 five-sets, 49 double ridges and 14 triple ridges. In the lexicographic orientation the first binary-independent rows give an actual minor −3. The signed boundary has binary rank 28 and ternary rank 27, with a ternary relation supported on all columns. Thus precisely three is the lattice index. Exactly seven other five-sets use only its occupied four-ridges: the cyclic intervals of length five in C7. For each resulting physical boundary y, integer replacement determinants on the very same 28 rows have absolute values 1 and 2, and the corresponding adjugate coefficients recover −3y on *every* physical row. The code cyclic_five_core.py at 01165e4e5b7680be7362b2c2b5c5725c45a1c749 verifies these statements without external packages. An extra vertex cannot occur in a column supported on these rows.

## Complete finite reduction

Choose a smallest closed independent family with at most 28 members, on its actual v vertices. Choose a minimum-degree vertex a, and let L be its tetrahedral link. Every active triangular subface of L has at least two cofaces. If any component of L in triangle adjacency consists of the five tetrahedral faces of a five-set t, replace the cones on that component by t. The five-set t was absent, since otherwise their six columns would be dependent. Every base tetrahedral multiplicity is unchanged and the affected apex-triangle ridges disappear completely. Every binary dependence in the result lifts by replacing the new column with the sum of the five deleted ones. Thus the strictly smaller family remains closed and independent. A nonempty closed tetrahedral family of size below eight consists of one such five-boundary. This last small fact can be read directly from the earlier closed-link census at 4d94e9c4b7ccb9d297a442fa73fe5a4bd0180bc0. Hence d=|L|≥8, d≤floor(140/v), and v≤17. On at most six vertices the only possible nonempty closed five-set family is a simplex boundary.

The generator enumerates every isomorphism type of closed tetrahedral link for 7≤v≤17 with 8≤|L|≤floor(140/v). It closes a representative singleton triangular ridge, allowing one fresh ground label. After a connected family closes, it can grow across any shared triangular ridge. It also glues different connected components with every possible intersection on the ground, subject to having no shared triangular ridge. The order-28 input has 305 links, of which 30 admit the preceding local weld.

For each other link the C++ checker adds non-apex five-sets until no base ridge has incidence one. Once the current family closes, a smallest closed family cannot properly extend it. Independence can be tested using just the non-link four-rows: any binary boundary supported on L is a cycle there and is the boundary of the corresponding apex cones. Branches contain the first allowed coface of an active singleton; earlier siblings are excluded. Vertex labels outside L are introduced one at a time. Every eventual vertex must have degree at least d. Every occupied edge needs at least four facets (its link is a closed triangle family), and every occupied triangle needs at least three (its link is a simple graph without degree one). The aggregate deficits can fall by at most 5, 10 and 10 per added facet, respectively. A set of pending ridges with pairwise union of size above five needs distinct new cofaces. For the final coverage bound, each existing-label candidate can retire at most its number of currently pending rows; a face using a new label retires at most one. The code overcounts all possible additional savings. The vertex requirements in that count are necessary of every future coface already at the current state.

The exact run visits 11,501,387 states and eliminates 121,809 dependent candidate extensions. All 305 link rows finish with cut=0. There is one terminal, with 14 apex and 14 nonapex facets on eight points. In the receipt's ground labels, the cycle order is (0,3,1,2,5,6,4) and the apex is 7. This is the family above. Starting from a nonclosed family, removing unique-ridge pivots produces triangular blocks. In particular every binary-independent family of at most 27 five-sets has a triangular full-column minor.

## Consequence for the original question

For any true original X of codimension five, form A=X* on its original ground. A contains the full two-skeleton and is integral-acyclic. The image of its physical fourth boundary is the full lattice of three-cycles, hence primitive. Its rank equals the number r of missing top facets needed in an extension, namely binom(m−1,4) minus the number of old top facets. To see the rank identity, the number of three-faces of A is binom(m,4) minus that same old count. Exactness and the complete two-skeleton give rank(∂3)=binom(m−1,3).

For r≤28 choose a binary column basis of ∂4, using primitivity to identify its number of columns with the rational rank. Unless it is the exceptional 28-set type, peeling gives actual physical rows with a unit minor. In the exception there must be a physical column outside the index-three lattice, since the full image is primitive and has that same rational span. It is one of the seven checked columns, and a literal one-column exchange supplies the unit. By the standard chain-basis/duality criterion one can retain the selected fourth-boundary *columns* as a basis of all three-cycles along with its entire old three-skeleton, obtaining an acyclic four-complex; its dual is the required extension. This argument applies for any ground size. The unrestricted original remains open.

## Replay

In this directory at 70201561f4f7f064ae74d791332c7431e82e67df run

```sh
node minimum_five_set_links.cjs 28 > regenerated.links
cmp regenerated.links five-set-carriers-28.links
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pipe five_set_carriers.cpp -o five_set_carriers
./five_set_carriers 28 3000000 < regenerated.links > regenerated.log
cmp regenerated.log five-set-carriers-28.log
python3 cyclic_five_core.py
```

SHA-256 for the input is 4e4f5c93ba979bc14744cf472f7a8ad209c582ffe95764822b91ff9b9fff6980. For the complete checker output it is 42207dda77d521f1def03c624c709848c6132f1f0782663a7178977c458950a9. The native checker exited zero. These are exhaustive finite computations in ordinary integer and binary arithmetic. They have not been translated into a Lean proof of the unrestricted problem.
