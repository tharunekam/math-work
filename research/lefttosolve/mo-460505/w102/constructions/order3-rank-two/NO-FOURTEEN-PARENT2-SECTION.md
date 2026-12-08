# No fourteen-label section obtained by four deletions from saturated parent 2

Conditional on the regular ternary translation model (2187,3,27), order-three Jordan type (3,3,1). This excludes a precisely specified family, not all fourteen-label sections and not MO 460505.

Use the coordinate and cap conventions of CHART-NORMAL-FORM.md, the six parents in SINGLE-SECTION-CENTRALIZER.md, and the established bound of fourteen exterior orbit labels in each invariant section from NO-FIFTEEN-LABEL-SECTION.md. Parent 2 has fixed quadrangle (1,4,10,13) and zero-height masks (3154449,2753569,67117312,16781440) of sizes (6,6,3,3). We test every fourteen-element subset of its eighteen exterior labels.

## Exact finite reduction

The putative fourteen-label section fixes 46 physical short points (four fixed points and 14 exterior triples). All 22 additional exterior labels must be of nonzero height, since every invariant section has at most fourteen labels. There are 216 such candidate orbits. Reject any orbit that creates a projective collinear triple with the fixed points or itself. Reject pairs of candidates whose union with the fixed cap has a collinear triple. A pair of compatible candidates also forbids a third candidate if a physical triple uses all three. For distinct projective points represented by x,y, the other two points on their line are represented by x+y and x-y. Thus these single, pair and triple tests are exhaustive for the cap constraint. Impose the prior bounds of twelve labels per chart, six per chart-height layer and fourteen per each of the nine invariant sections. No host-weight inequalities or numerical relaxations are needed in this family.

The JavaScript stabilizer census enumerates the invertible maps
```
(a,z,j,t) -> (M a + u z + P j + R t, s z, M j + P t, M t)
```
from SINGLE-SECTION-CENTRALIZER.md, with M invertible, s nonzero and P,R arbitrary. Check the existence of (u,s) preserving the fixed quadrangle; their actual values do not affect the zero-height action. For each of the eight allowed M, each of 81 P and each of 81 R, check directly that the images of the eighteen orbit labels permute that parent. Six distinct permutations survive. Acting on the 3060 four-deletion masks gives 516 disjoint classes: twelve of size three and 504 of size six. Each class is explicitly enumerated; the partition code checks disjointness and complete coverage. This uses actual commuting invertible maps, not mere equality of numerical invariants.

Each representative is extended by an exact greedy-color clique search. Coloring the compatible graph into independent sets bounds the maximum possible extension by the number of colors. Branch on a candidate, intersect the remaining mask with its adjacency, remove all third-orbit conflicts from already selected pairs, and decrement each applicable chart/layer/section capacity. Once a capacity is exhausted remove its remaining candidates. The reverse branch ordering provides a second traversal of the same physical compatibility graph; the pair compatibility is also checked directly against the cap predicate for every pair. No node limit or timeout is included in the algorithm.

| Class interval (zero-based inclusive) | Classes | First traversal nodes | Second traversal nodes | Size-22 leaves |
|---|---:|---:|---:|---:|
| 000–059 |60|15877|12331|0|
| 060–179 |120|28690|31696|0|
| 180–299 |120|28177|30928|0|
| 300–419 |120|23852|38258|0|
| 420–515 |96|22112|31394|0|
| Total |516|118708|144607|0|

The original combined replay call hit its execution deadline after the third additional interval had been durably committed; the final interval was read back as absent and then executed separately. All five receipts were read and compared with the pinned partition, including each four-deletion set.

## Independent C++ replay, without stabilizer orbits

The independent verifier constructs all 324 exterior orbits using the explicit formula for the three points (rather than iterating the automorphism), together with the four fixed points. It enumerates physical line triples globally, maps their three points to orbit owners, and stores forbidden singleton, pair and triple supports before any choice of base. It then processes all 3060 deletion masks directly, with no orbit quotient. It constructs the graph from these precomputed clauses, subtracts base pairs, and independently searches extensions with chart, layer and section capacities. All 3060 rows complete, with zero survivors. In particular, the JavaScript stabilizer reduction is not needed to trust the exclusion. Exact executed output:
```
rows 3060 nodes 666628 leaves 0 minC 108 maxC 116
```
Compiler g++ (Debian 14.2.0-19) 14.2.0. Command: g++ -O3 -std=c++17 verify-fourteen-parent2-independent.cpp -o verify-fourteen-parent2-independent && ./verify-fourteen-parent2-independent. Exit 0. The published source Git blob 229ed4af714137282d52ab6ba7ae2ece6afba702 equals the executed local bytes; SHA256 98f598f628047ce60ca140456c31331ad44647638f6349d1750700e1a4314c34.

## Immutable evidence

- Stabilizer enumeration: 1ee98f1cc966a628f151e9294ff69ca5604bc8cf; partition: 103aa2122fd41396d3d1b8d9f6a03666b0c4c7d7.
- JS source commits in interval order: a0aeb14ec87cac934c52ec7f632c000e635f5e4b, 83f445af748a77ed304250a0bc8954ab4d17e471, 8a59c673e32bbf135508f926ac0b465efecf5b1b, 8ecec11a9e817e4b4c86be1f1230c92d963ba9b5, e542d96fdd7cb77c9fb774b1f4d705da2eaf44a1. Exact per-row receipts are in the corresponding fourteen-parent2-classes-*.receipt.json files.
- Independent C++ source: b6def1f391888f54c4c2ad6d815e6172e0b21412.

The result applies to any section equivalent to one of these subsets under the stated commuting linear transformations. The other five saturated parents and fourteen-label sections without an eighteen-label parent are not resolved here. No signed-placement search interval, registry ownership or root publication state is changed. No Lean kernel claim.
