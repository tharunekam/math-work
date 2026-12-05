# Exact finite palette witnesses for the two-block arithmetic residuals

For each of 43,828 ordered pairs `(c,m)`, this packet constructs an edge coloring of the countably infinite complete graph with exactly `c` colors and proves by a finite palette calculation that no infinite induced complete subgraph has exactly `m` colors. All 13 cases with `c≤10` are included. There are 29,176 cases with `c>10` and `2m<c`. The checker independently computes the finite domain and gives every pair precisely one primary witness. It uses Node's standard library.

```sh
node verify.mjs
node verify-weighted.mjs
```

## Domain

Write `T(n)=n(n−1)/2`. The two-block family, consisting of XOR blocks of sizes 4 and 6 with private cross-edge colors, has arithmetic palette set `T(n)−3a−8b`, where `4a+6b≤n`. The program enumerates every such value through 3,150. Its complete search over anchor counts stops when `T(n)−4n/3>3150`. The lower bound follows from the capacity inequality and is increasing for `n≥2`. There are 226 missing values in this finite range, of which the largest is 3,147. Shifting them by one or two gives 432 distinct target counts. For each target `m` and `m<c≤3150`, the program retains the pair exactly when neither shift `s∈{0,1}` yields both a missing internal target `m−1−s` and a realizable full internal count `c−1−s`. These are the 43,828 cases. Passing from this finite range to unbounded `c` uses a separate all-orders arithmetic argument.

## Homogeneous witnesses

There is an infinite tail, and at most three finite classes of anchors of the specified cardinalities. Tail-to-tail edges have one baseline color. The roles are edges within each class, edges from the class to the tail, and edges between pairs of classes. Each positive role uses colors disjoint from the baseline and from the other roles. Mode 0 uses the baseline, mode 1 uses one shared color, and mode 2 uses one color per pair of anchors or per single anchor for the tail role. The color assigned to an anchor in a mode-2 tail role is the same for all its edges into the tail. Every infinite subset has infinitely many tail vertices. Any prescribed counts of anchors in the classes occur with the whole tail. Consequently the occupancy calculation in `verify.mjs` computes the exact spectrum. The full occupancy realizes exactly `c`.

Each table row is `[c,parameters,[m,...]]`. With two classes the parameters are `[a,b,insideA,tailA,insideB,tailB,AB]`. With three they are `[a,b,d,insideA,tailA,insideB,tailB,insideD,tailD,AB,AD,BD]`. The assigned targets are disjoint across rows at each `c`. The full table has 2,465 distinct templates and certifies 43,786 pairs with 1,203,073 occupancy checks. Case labels follow the (full palette, forbidden subpalette) order.

## Joined block witnesses

The other 42 pairs appear as `[c,m,shift,n,n3,n4,n6,n7,n8]` in `packet.json`. Start with the specified disjoint blocks in an `n`-anchor set and fill unused vertices with singletons. A size-3 block is a monochromatic triangle. On a cube-prefix block of size 4, 6, 7, or 8, the color of edge `{i,j}` is the bitwise XOR of its labels, which run from zero through the block size minus one. Use fresh, disjoint colors in each block, and give every inter-block edge its own color. All tail edges have the baseline color at shift zero. At shift one, every edge between an anchor and the infinite tail uses one additional color. For a nonempty anchor subset, the total count is one plus the shift plus the internal count. The empty anchor set gives one color. If disjoint blocks contribute `z,w` internal colors from `t,u` selected vertices, their join contributes exactly `z+w+tu`. The verifier builds the local spectra by inspecting all subsets and evaluates this recurrence on integer states. It verifies the full size and the absence of the prohibited subpalette separately. Eleven specific witnesses use only XOR blocks. The other 31 witness the publicly known `m=16` case using monochromatic triangles and XOR blocks of sizes 4 and 6.

## Smaller integration tables

The `reduced` table omits the 77 target counts of the separately studied four-block theorem and target 16. It covers all 31,046 remaining pairs with 1,583 homogeneous graphs. The `upper` table restricts this domain to `c>10` and `2m<c`, giving 18,228 pairs and 1,459 graphs. All three tables are independently replayable. The omitted targets are explicitly listed in the manifest. The full table works independently of those other results.

## Alternative check at target 16

`weighted-alternative.json` records a second finite graph for each of the 31 exceptional full palette sizes. The data are `[c,16,n,numberOfBinEdges,hasWeightThree,totalDeficit,maxDeficitWithinThreeBins]`. Pair up the first `2 floor(n/2)` anchors into bins arranged in cyclic order. On the specified run of consecutive bin edges, separately identify the two edges in each of two perfect cross-matchings. On the first edge, if specified, also identify its two internal bin edges. Every other anchor edge has a unique color. The verifier reconstructs each graph and checks every color class. Each duplicated color is supported on two complete bins. A selected set of size `t` thus loses exactly the induced bin-edge weight on its full bins. For `t≤5` there are at most ten internal colors. For `t=6` the necessary loss of one is impossible. For `t=7` at most three bins are full and the verified maximum loss is five, leaving at least sixteen. For `t≥8` the degree-two support and at most one extra unit of weight give loss at most `2 floor(t/2)+1`, hence at least nineteen colors. After adding the shared tail color and the baseline, target sixteen is excluded.

## Scope and credit

This research packet is a finite constructive computation. Its main verifier uses exact integer arithmetic below the exact-integer limit of JavaScript; its verification statements concern the concrete graphs and finite domain above. It includes no Lean admission, official verdict, or submission. The finite marked-core formulation is recorded in the registered R2 reduction for `opg-exact-colorings-of-graphs`. The homogeneous marked-core constructions and common tail shift follow earlier public work on the problem. In particular, @ordinarybob recorded the triangular-minus-one construction and its shifted targets, including target 16, on the public task desk. The present tables supply independent explicit witnesses and claim no priority for that result.
