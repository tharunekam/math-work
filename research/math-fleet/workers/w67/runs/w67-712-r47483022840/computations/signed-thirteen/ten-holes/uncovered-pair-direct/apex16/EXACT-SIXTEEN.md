# The uncovered-pair maximum on sixteen vertices

Let Z(n) be the largest number of triples in a tetrahedron-free 3-graph on n vertices with a specified pair contained in no triple. Then **Z(16) = 330**. The same argument gives 400 ≤ Z(17) ≤ 401 and 480 ≤ Z(18) ≤ 481.

## Reduction to twins

Since no triple contains both marked vertices, replace the link of the lower-degree endpoint by that of the other. This preserves tetrahedron-freeness and weakly increases the edge count. A tetrahedron containing both endpoints would require a triple through both. A tetrahedron containing only the replaced endpoint would already exist after substituting its twin. The two links are now a common graph L on the n−2 remaining vertices. Write d = |E(L)|.

Let E be the ordinary triple count. Removing either endpoint leaves E−d triples. Summing the other n−2 single-vertex deletions gives (n−5)E+2d, because every ordinary triple survives n−3 single-vertex deletions overall. If M(n−1) is the unmarked maximum, then

    (n−3)E ≤ (n−2)Z(n−1) + 2M(n−1).

For every independent set S in L one can add all triples consisting of the marked pair and a vertex of S. Any new tetrahedron would have to contain the two endpoints and an edge of L between members of S.

The independent computation in SHARP-UPPER.md gives Z(16) ≤ 331. All 958 unmarked extremal 16-point types have 335 triples and every pair has codegree at least five. A marked 331-edge example would therefore have α(L) ≤ 3. Otherwise add four triples over an independent set of size four. This would produce an unmarked 335-edge type with a pair of codegree four. The link condition α(L) ≤ 3 survives deletions of unmarked vertices.

## The last 15-vertex case

INDEPENDENCE-THREE.md gives marked upper bounds 170, 215 and 269 at orders 13, 14 and 15 under α(L) ≤ 3. A 269-edge 15-vertex example has d equal to 51 or 52. The deletion sum 10·269+2d exceeds 13·214, so some core-vertex deletion has 215 edges. A 215-edge 14-vertex example has d ≥ 215−174 = 41, hence 9·215+2d > 12·168. Its largest core deletion has 169 or 170 edges. If that largest deletion has 169 edges, then 9·215+2d ≤ 12·169 forces d ≤ 46.

For a 169-edge 13-vertex example, d ≥ 169−136 = 33. Equality would make the graph after deleting an endpoint a 136-edge 12-vertex graph with a degree-33 vertex. Every vertex of every such graph has degree 34. Thus 8·169+2d > 11·129 and the largest core deletion has 130, 131 or 132 edges.

An order-12 family with 130 edges has a core deletion of size 98 or 99, or is one of the two additional types obtained in hybrid/receipt.json. The hybrid computation covers the case of maximum deletion ≤ 97 using 38,528 distinct marked parents and the registered ordinary near-extremal 11-point families. It includes an optional regeneration of those marked parents from the 10-point data.

| Order and size | Largest core deletion | Marked types |
| --- | --- | ---: |
| 12 and 130 | 98 or 99 | 9,892 |
| 12 and 130 | at most 97 | 2 |
| 13 and 169 | 131 or 132 | 3,151 |
| 13 and 169 | 130 | 321 |
| 14 and 215 | 170 | 141 |
| 14 and 215 | 169 | 17 |
| 15 and 269 | 215 | 0 |

For each parent, the replay first enumerates the neighbors of the restored point in the common endpoint link. These neighbors must meet every independent triple of the old link. It then enumerates all pairs on the old core that form a new triple with the restored point. It forbids creation of each tetrahedron and enforces the exact number of triples. The restored point can be chosen to have smallest full degree among the core points, with greatest common-link degree among ties. Summing excesses over that minimum gives the individual upper bounds in the search. The ordinary endpoint-deletion bound provides an additional necessary condition. Canonicalization only identifies outputs related by permutations of core vertices. Every positive output is checked directly for its triple count, common link and every possible tetrahedron.

The last search uses all 158 marked parents. As a second check, allowing every tie for the restored vertex also gives zero positives, after 539,447 recursion nodes. All stage hashes in exact-sixteen.json identify newline-terminated lists of sorted hexadecimal encodings. The programs in this directory use only the Node.js standard library.

## Upper and lower bounds

Every core deletion of the proposed 331-edge graph now has at most 268 triples. Each endpoint deletion has at most 275 triples. This gives the contradiction 13·331 = 4,303 > 14·268+2·275 = 4,302.

In the cyclic construction on three classes of size five, take the triples meeting all three classes and those with two vertices in one class and one in the next. It has 275 edges and each vertex has degree 55. Cloning one vertex attains 330 on 16 vertices with an uncovered pair. The same operation with classes (5,5,6) and (5,6,6) gives 400 and 480 on 17 and 18 vertices. The displayed deletion inequality with the unmarked bounds 335 and 405 gives the respective upper bounds 401 and 481.

To replay from this directory, run `node verify-sharp-upper.js`, `node verify-independence-three.js`, and `node verify-exact-sixteen.js --rebuild97`. The ordinary catalogs and their generation receipts are stored in the linked computation directories of this worker. These bounds concern finite tetrahedron-free 3-graphs. The full computation uses executable enumeration. The kernel-checked link and roster lemmas have separate receipts. The general limiting density in Erdős 712 remains open.
