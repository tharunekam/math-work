# Complete exclusion of the A histogram

There is no twelve-vertex E127/H3 directed system with three disjoint holes, signed degree 31 at every vertex, all signed pair codegrees at most six and outgoing-degree histogram [0,0,0,2,4,6]. This packet proves the finite exclusion using two different final enumerations. It does not assert a Lean kernel derivation.

The bound on isolated pairs and the blank-four-set lemma used in the initial low-vertex census are in tree 8716f58e42b84f5b24dbe5f7b17433af47b0425e. The analytic bounds on pairs meeting a hole and on vertex degrees are recorded in the same E127 development.

## Low-vertex coverage

The README and source files of the initial packet are retained. Its 16,942 labelled six-vertex graphs reduce to 1,711 canonical low orientations, then 349 low skeletons after necessary quartet and pair filters. Attaching the three holes produces 1,637 marked inputs. Quotienting their residual low automorphisms gives 1,569 distinct marked cases.

The independent low generator starts from all fifteen low pairs and branches on each of their three possible states. It uses weighted incoming-degree equations and a weaker pair lower bound without imposing a hole partition. Its 1,362 unmarked low orbits are stored verbatim alongside the independent source and receipt.

Marking all hole partitions on this separate roster gives 1,670 canonical patterns. Every primary canonical pattern appears. Each of the 101 extras requires more than six incoming plus outgoing arcs between one low vertex and the six high vertices, contradicting absence of opposite arcs. After applying that elementary capacity test, the two marked input sets agree exactly. The comparison is reproducible for each of the nine isolate placements.

## One high vertex at a time

Fix the six low vertices and one of the six high vertices y. Every pair yu with a low vertex has three possible states. The primary generator examines every one of the 729 states on the six pairs.

If y sends to s low vertices, its required outgoing count toward the five other high vertices is 5−s. Its incident fork count equals ten own-centred forks, the contribution d_u−1 from every incoming low vertex u and four times its remaining number of incoming high vertices. The resulting number must be integral and nonnegative. Both residual counts together are at most five.

All forks and ordinary triples on these seven fixed vertices are already determined. A designated hole cannot contain a fork, and every four-set must omit an ordinary triple. The generator checks these conditions, including the four-sets with three low vertices and y.

For a pair uy, its known contribution consists of the endpoint-centred forks and every known low common predecessor. Let a be the number of remaining incoming high arcs at u, excluding a possible y→u, and b the incoming high count at y. The possible number of common predecessors among the other five high vertices lies between max(0,a+b−5) and min(a,b). An off-hole pair requires four through ten forks, and a pair on a hole requires two through nine. The intervals must overlap.

The independent generator directly reconstructs all 35 triples and all 35 four-sets on the seven vertices for every ternary state. It explicitly counts the induced pair forks and then restores only endpoint forks through the missing five high vertices before applying the common-predecessor interval. It does not call the primary candidate generator.

## Combining the six high vertices

For each low vertex u, all six selected high-vertex states must give its exact prescribed counts of incoming and outgoing high arcs. The primary depth-first search adds fifteen further necessary pair-fork incidence intervals. It visits 65,932 nodes over all 1,637 inputs and has no complete cross assignment.

The independent search splits the high vertices into two triples. Each triple assignment contributes twelve integers in the range zero through three, counting its incoming and outgoing arcs at the six low vertices. The first triple's twelve integers are packed as base-four digits. For each assignment to the second triple, the algorithm computes the exact necessary complement and looks it up. Negative or greater-than-three complement digits are rejected before packing. No permutations or ordering restrictions are used.

Across all cases, the independent replay enumerates 4,553,907 assignments on the first triples and 4,480,287 on the second triples. There are zero matching twelve-coordinate marginal vectors. Thus even the cross-arc marginal equations cannot be met. The remaining high-pair orientations do not enter this final contradiction.

Two feasible test systems, including one with nonzero incoming and outgoing marginals, each return exactly one matching assignment. An impossible test system returns zero.

## Reproduce

Run `node replay-all.js`. The script regenerates the primary low roster, compares it byte-for-byte with marked.json, rechecks the independent low roster, runs every primary seven-point generator and cross search, then runs the independent reconstruction and meet-in-the-middle search. It asserts the recorded counts before returning success.

The recorded run used V8. The native executor was offline and a Lean kernel replay of this finite census is pending.
