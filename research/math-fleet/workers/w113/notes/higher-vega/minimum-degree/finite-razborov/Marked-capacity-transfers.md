# Transporting marked capacities below 20/59

Every finite triangle-free graph with minimum degree at least **28001 n / 82603** has a set of exactly floor(n/2) vertices spanning at most n²/50 edges. The new ratio is 20/59 − 1/4,873,577. There is also a local statement. In a graph with eleven specified Grötzsch marks, require degree at least **36001 n / 106203** at the marks and at one representative of each occupied hard profile. This also suffices for a floor-half of cost at most n²/50, with every other degree unrestricted. The five hard profiles are the original masks 417, 834, 676, 360 and 720.

The closed certificate at 20/59 supplies normalized unordered half energy 1999/100000 in the disjointness graph of the permitted profiles. Its half selectors operate on any nonnegative capacity vector satisfying the eleven mark rows and its stated average hard availability row. All 8,678,432 Gram checks for the six cases are in [Closed-twenty.md](Closed-twenty.md). In particular, the corrected capacities below need only satisfy those original linear hypotheses.

| Hard profiles, up to symmetry | Degree required for this case | Vertices tested | Integer transfer recipes |
|---|---:|---:|---:|
| None | 20001/59003 | 584 | 530 |
| One | 20001/59003 | 2,666 | 2,185 |
| Adjacent pair | 20001/59003 | 3,980 | 2,729 |
| Opposite pair, with optional intervening profile | 28001/82603 | 1,768 | 921 |
| Spread triple | 36001/106203 | 792 | 529 |

## Correcting every supply vertex

Write d=(20k+1)/(59k+3), with k=1000, 1400 or 1800 as specified by the row. The 104 signed generators from the original marked incidence inversion now use the deficit 10−29d=(10k+1)/(59k+3). The geometry checker reconstructs them from the literal graph. At each of these parameters every tight coordinate on each signed generator is nonzero and each column has at most one negative tight coordinate. Thus the same independent-equality and signed-minor enumeration used in the closed proof covers the nonnegative capacity polytope. Impose the one average hard incidence inequality when the branch requires it. Intersections with the cut are retained whenever the dimension test allows an edge. Extra segment intersections are valid points. The retained lists cover the entire feasible set by convex combinations.

For each resulting vertex x, the packet prescribes rational transfers of capacity from one marked profile to another. A transfer of integer weight w moves w/500000000. The weights in each nonempty recipe total 10000. On all 9,790 vertices, direct integer checks establish the corrected capacities y are nonnegative, normalized, supported on allowed profiles, have all required incidences at least 20/59, and satisfy TV(x,y) ≤ 1/50000. The two hard directions in the fourth row are compulsory, with the middle direction optional. The corrected vector is allowed to use legal profiles of the indicated family regardless of whether those classes were originally occupied.

For an arbitrary x in a row, use the same convex coefficients for the corrected vertices to obtain a single y. Linearity preserves every required incidence and convexity gives the same variation bound. Select the closed-theorem half in y, clip at the x capacities and restore the lost mass using spare capacity. At most 1/50000 mass is moved. For normalized unordered disjointness energy the gradient at a half lies between 0 and 1/2 in every coordinate, even on the empty-profile diagonal. Integrating on the segment between the two halves bounds the increase by 1/100000. This gives 1999/100000+1/100000=1/50. Lift the resulting half to the physical graph, thin if necessary and successively transfer between two fractional physical vertices. Concavity along such a transfer produces an integral floor-half with no greater cost.

For the local assertion, the [population inequalities](Hard-occupancy-degree-bounds.md) rule out four and five occupied hard profiles at the stated local cutoff, which exceeds 22/65. For the global assertion, the [physical neighbor restrictions](Witness-neighbor-restrictions.md) exclude four directions and spread triples whenever δ>n/3. The only required rows are then the first four. For a non-three-colorable graph use the maximal triangle-free supergraph and Grötzsch marking of the original closed theorem. A half selected there is valid in the original graph. The three-colorable branch follows from Bedenknecht, Mota, Reiher and Schacht, Corollary 1.3(b).

Run `node verify-marked-capacity-transfers.mjs`. It reads the original marked graph, compressed Gram recipes, and five integer transport packets. It rebuilds the rational supply lists and checks every destination vector before comparing with `marked-capacity-transfers-replay.json`. The two underlying theorem replays are `node verify-jin-twenty.mjs` and `node verify-neighbor-branches.mjs`. These are finite exact certificates and a mathematical reduction.
