# Maximum edge count at a specified pair codegree

Let P(n,c) be the maximum number of triples in a tetrahedron-free 3-graph on n vertices with a designated pair of codegree exactly c. The complete finite computations used here give these bounds on 16 vertices.

| c | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower |330|331|332|333|334|335|335|335|335|335|335|334|332|329|325|
| Upper |330|331|332|333|334|335|335|335|335|335|335|334|333|329|325|

Deleting all c triples through the mark gives P(16,c) ≤ 330+c by the exact uncovered-pair bound in signed-thirteen/ten-holes/uncovered-pair-direct/apex16/. The unrestricted maximum is 335. Across its 958 extremal types, the only pair codegrees are 5 through 10. The first representative realizes every one of them. Deleting selected edges through its 5-pair supplies all five lower endpoints. For degree 11 the complete 335-edge roster gives the upper bound 334. For degree 14, the 14 remaining vertices support at most 220 triples. For each pair of old vertices at most one of the two one-root triples is possible, giving 220+91+14 = 325. Every lower bound in the table has an explicit labelled witness.

## A bound when a single old vertex lies outside the marked neighborhood

Let the mark be a,b. There are c=n−3 neighbors W and one outside vertex z besides the mark. The induced graph on the old m=n−2 vertices has q triples. Define its ordinary link at z on W and let α be its independence number. Among the one-root triples, each of the C(c,2) pairs in W supports at most one, and each z–W pair supports at most two. Write B=C(c,2)+2c and let ℓ be the deficit from B.

Call w deficient if either azw or bzw is absent. Each deficient w costs at least one unit. A pair xy of nondeficient vertices with zxy present must have both axy and bxy absent, since either would create a tetrahedron. Such a blank pair costs a further unit. The deficient vertices, together with one endpoint from each such blank pair, cover the whole link at z. This gives c−α ≤ ℓ. Consequently

    E = c+B−ℓ+q ≤ B+q+α.

On m=14, all 4,004 marked centres in the 286 ordinary 220-edge extremals have α equal to 4 or 5. The respective multiplicities are 371 and 3,633. For α=6 this gives q≤219. The registered bounds with an independent set of size 7 or 8 give q≤217 and q≤214 respectively. For α≥12 the direct degree bound q≤174+C(13,2)−C(α,2) suffices. Maximizing q+α gives at most 225 and B=104 gives P(16,13)≤329. The witness puts 44 red and 52 blue pairs on a 220-edge old graph and includes the 13 marked triples.

On m=13 the 138 ordinary 174-edge graphs have 791 centres with α=4 and 1,003 with α=5. The registered 7-set and 8-set caps are 171 and 168. The same calculation gives q+α≤179. Since B=90, P(15,12)=269, attained by the supplied colouring.

The registered single-centre estimates and their prerequisites are in the immutable marked-214-269 packet, tree 4ba73e5837ef06beb455138d6d165800a6638678, mounted as single-centre-caps/. Run `node verify.js` in this directory. It checks every four-set of all labelled archive witnesses, the entire 335-edge pair histogram, the link-independence profiles of both smaller extremal rosters, and the deficit arithmetic. The complete two-outsider search in two-outsider/UPPER-333.md excludes 334 at c=12, leaving 332 or 333. The limiting problem remains open.
