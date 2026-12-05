# A physical unit on every genuine fixed one-ball Moore filling of degrees 3 and 5

Use W01's minimal coherent one-ball model at `cd97f75976c0a8368f0ecf97e35b75cd25c3a37f:research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/theory/SHORT-SEAM-TWO-DISKS.md`. The degree-three disk has five occurrences and three target sectors $A_0,A_1,A_2$. The degree-five disk has three occurrences and five target sectors $B_0,\ldots,B_4$. Its integral-acyclic filling has a full-column unit minor and an integral spanning two-tree on every fixed triangulation satisfying the stated genuine relative conditions, at every target circle length.

The mark-tree reduction is the single-ball instance of `MooreAllMarkedTrees.md`. Every lift of a fixed seam edge has a corridor of tetrahedra, giving the positive-incidence column $A_i+B_j$ after changing the signs of the old $B$ rows. These 15 marked paths are connected and pairwise disjoint. Grow them into connected clusters covering all tetrahedra, preserving one mark per cluster. Physical ordinary facets select a spanning tree inside every cluster and a tree of the clusters. The sum of all marks is $b=(5,5,5,3,3,3,3,3)$. For any omitted tree edges, elimination of the retained ordinary tree rows gives actual rooted-subtree sums $v_1,\ldots,v_t$ and $b$ by a triangular unimodular column change. An actual sector-row unit of $[b,v_1,\ldots,v_t]$ lifts to a full-column unit.

If two leaf marks share $A_i$ and have distinct $B_j,B_k$, the actual rows $A_i,B_j,B_k$ give the matrix with rows $(5,1,1),(3,1,0),(3,0,1)$ of determinant $-1$. Thus, in any failure, the leaf types are the graph of a partial function from the three $A$ sectors to the $B$ sectors. Up to permutation of the sectors, the six possible lists of nonempty fiber sizes are shown below. Root the tree at a leaf $g$ of the first fiber. For each distinct leaf type take one fixed leaf cut as its anchor, using $g$ as a cut by complementing against $b$ if necessary.

| Fiber sizes | Closed subtree vectors | Largest number of marks |
| --- | ---: | ---: |
| 1 | 64 | 6 |
| 2 | 75 | 6 |
| 1, 1 | 261 | 11 |
| 3 | 77 | 6 |
| 2, 1 | 39 | 6 |
| 1, 1, 1 | 24 | 7 |

For a profile with $s$ used $B$ sectors there are at most $3s$ leaves, since each such sector occurs just three times. Any nonroot subtree has at most $3s-1$ children and sum at most $b-g$ coordinatewise. Initialize its candidate vectors by the leaf types. Combine any nonempty multiset of up to $3s-1$ candidate children with one of all 15 possible marks. Discard a construction when it exceeds capacity, when some actual square row minor of $[b,v,\text{any subset of leaf anchors}]$ is a unit for the new parent vector $v$, or when such a minor of $[b,u,w]$ is a unit for a sibling pair or child-parent pair. The columns are all cuts of one tree. A repeated selection of the same actual cut yields zero determinant (also for a complementary selection modulo $b$).

Closing under these rules gives the displayed table. The fixed point contains every nonroot subtree of a tree without a unit, by structural induction. The root has a single child of size 14, larger than each of the six bounds. Hence the physical unit always exists.

The exact replay is `node research/math-fleet/workers/w112/gen2/MooreThreeFiveTree.js` at `1960fef333c285f861925888a6af868601be1310`. Its determinant arithmetic uses JavaScript BigInts. W112 independently ran the complete calculation with exterior products and recovered the same six maxima. W01 supplied the underlying geometric model, the short-circle result and the all-length result after graph precompletion. The theorem here allows arbitrary lengths on the original mesh without graph precompletion. It is a computer-assisted ordinary proof, and makes no assertion of Lean verification or of the unrestricted registered MO-364725 conclusion.
