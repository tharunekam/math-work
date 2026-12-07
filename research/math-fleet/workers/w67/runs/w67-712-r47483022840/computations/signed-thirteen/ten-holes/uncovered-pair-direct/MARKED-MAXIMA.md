# Exact marked ordinary maxima through thirteen points

Fix an uncovered pair in a tetrahedron-free 3-uniform hypergraph. The maximum number of ordinary edges on 10, 11, 12 and 13 vertices is respectively **72, 99, 132 and 170**. In particular a 171-edge family on thirteen vertices covers every pair. In the ten-hole signed argument, the existence of the uncovered special pair suffices for a contradiction at E=171.

## Counting and doubling a link

Write Z_n for the marked maximum and M_n for the unrestricted maximum. Single deletion gives (n−3)Z_n ≤ (n−2)Z_(n−1)+2M_(n−1). Using Z_10=72 and the previously established M_10=75, M_11=102 and M_12=136 gives successive upper bounds 99, 132 and 172. Each endpoint has degree at least E−M_(n−1). The sum of sizes after the n−2 nonendpoint deletions equals (n−5)E plus the sum of the two endpoint degrees. This identity follows by counting core edges and edges meeting exactly one endpoint separately.

A core K and an endpoint link L extend to a legal marked family with two copies of that link if every triple of K has at least one pair absent from L. A hypergraph maximizing the edge count for its fixed order can therefore take two identical links: doubling its larger link preserves tetrahedron-freeness and the uncovered pair. A nonendpoint deletion of such a family still has identical links. We call the two marked vertices twins in this situation.

## All ten-point equality cases

The initial 3,793 missing-pair graphs are the labelled-orbit-verified roster from the direct ten-point proof. When there are at least 13 missing pairs, 72 edges could only be reached at m=13 with 42 core triples. Equality in 5|K|≤210 would put exactly one missing triple in every four-set. The 14 missing triples would then have 42 pair incidences, all distinct, on just 28 pairs. Thus these graphs do not attain 72.

For the other graphs, enumerate all ways to remove exactly enough triples to obtain 72 edges with doubled larger link. The finite search yields 108 labelled core choices on 23 representative missing-pair graphs. For each core, a second search lists every missing-pair set of the same size hitting all its triples. In every case the original link is its sole solution. Thus even before doubling, **every** maximum marked ten-point family already has identical endpoint links. An explicit permutation check on all eight labels and all surviving cores gives 36 isomorphism classes with a distinguished unordered endpoint pair, or 276,360 families on a fixed pair of endpoints and eight fixed core labels. The last count does not identify isomorphic families.

At 99, 132 and 172 the lower bounds for the nonendpoint deletion sum force at least 3, 4 and 7 deletions, respectively, attaining the preceding marked cap. If a marked pair has identical links in three distinct nonendpoint deletions, its original links agree: any pair on which they disagree survives at least one of those deletions. This also establishes the twin property for every 99-edge and 132-edge marked maximizer.

## Lifting the equality and near-equality cases

On adding one fresh core vertex, choose the subset T of old core points that become new common endpoint neighbours and choose its graph link J on the old core. This adds 2|T|+|J| edges. J must contain no triangle on an old core triple. It must omit each old common-link pair lying inside T to avoid a tetrahedron with an endpoint. These conditions test every four-set containing the fresh vertex. Degree lower bounds follow from deletion into the already bounded previous order. The enumerator branches on the first omitted pair in an unhit triangle, tests fixed edge count, and uses disjoint unhit triangles and degree bounds for pruning. An independently recomputed full family check is part of the replay on every positive child.

| Target | Distinct input parents | Labelled restorations | Distinct twin types |
|---|---:|---:|---:|
| E99 on 11 | 36 | 132 | 26 |
| E132 on 12 | 26 | 24 | 8 |
| E172 on 13 | 8 | 0 | 0 |
| E98 on 11 | 1,260 | 9,508 | 1,103 |
| E131 on 12 | 1,129 | 3,525 | 439 |
| E171 on 13 | 447 | 0 | 0 |

The near-equality inputs arise as follows. At E98 on 11, some nonendpoint deletion has at least 71 edges since 6·98+2(98−75)>9·70. At E131 on 12 the corresponding inequality is 7·131+2(131−102)>10·97. At E171 on 13 it is 8·171+2(171−136)>11·130. Thus each generation needs only the two adjacent parent levels in the table. At E71 on 10 with doubled links, a missing-pair graph with 11 or more pairs would require at least 37 ordinary triples on the eight core points, contradicting M_8=36. All 1,501 remaining missing-pair graph representatives were checked. There are 5,771 labelled core solutions on 167 representatives, yielding 1,224 marked twin types. These supply the other ten-point input level.

The 447 final parents consist of the 439 E131 twin types and the eight E132 twin types. If an E171 marked family existed, doubling the larger link would preserve or increase the edge count. E172 has been excluded and the deletion bound excludes every larger count. The resulting E171 twin family would be among the restorations tested. The lower witness in `sharp-marked.json` has 170 edges and a distinguished uncovered pair, as checked directly over every four-set. No hole or direction assumption enters the result.

## Reproduction

First run `node verify.js` to verify the input roster. Run `node verify-marked-extremizers.js` for the ten-point classification and the first three extension rows. Run `node verify-marked-extremizers.js --near` for all near-equality rows. The calculations use exact integers. Native and remote-program calculations are distinct from the pending full Lean proof of the marked upper bound.
