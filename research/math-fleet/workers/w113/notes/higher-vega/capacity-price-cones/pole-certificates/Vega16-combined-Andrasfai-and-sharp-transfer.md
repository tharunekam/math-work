# Degree-free sparse halves on 65,420 original Vega16 support faces

For every one of the 65,420 indicated labeled supports, every normalized real weighting has a physical half with unordered energy at most 1/50. All original supports on at most eleven sites are included. The 116 remaining masks are exactly the supports without a graph homomorphism into either Vega13 or any Andrásfai graph. This exclusion concerns these two proof methods.

The earlier physical map certificate gives 65,268 supports mapping into the registered Vega13. The graph on target site list (0,1,3,4,6,8,9,10,11,12,13,14,15) has, in that order, precisely the 28 edges of the registered thirteen-site target. The new verifier checks this against the original adjacency. The unrestricted real-weight theorem on this target characterizes equality as well: the positive vertices must be a complete five-cycle blowup with class weights exactly 1/5. This applies to all 65,268 mappable faces. The original theorem and unconditional upper assembly are in `release/all-weightings/Vega13-equality.md` (Git blob 64e92b6e300ca963f58f6c3ecfdf475ed98369f5) and `release/all-weightings/Full-weight-scope.md` (a762acb017bc2e7308c942d36a9d9d53422ece99) at commit c4ab6fac075b0885dd570397eb5a604dc8658514.

**An equality consequence for the pole faces.** Each of the two 14-dimensional convex hulls in Pole-core-physical-half-and-sharp-hulls.md has precisely the same equality condition. If all three core color classes have positive mass, its physical strict estimate applies. Otherwise the explicit two-color collapse in that note maps the occupied support to the registered Vega13, whose above theorem applies directly. Conversely, a complete balanced five-cycle blowup attains 1/50 by projecting onto the balanced five-cycle. Thus this result covers every mixture of all 80 balanced pentagons attached to the chosen pole neighborhood, with arbitrary coefficients.

Ten additional maximal physical masks have explicit homomorphisms into the eleven-vertex Andrásfai graph F₄. Write its sites modulo eleven, with adjacency in differences 4 through 7. These maps cover 152 labeled masks outside the source Vega13 family. Bedenknecht, Mota, Reiher and Schacht's published Theorem 1.2 gives the sparse-half bound for every finite graph mapping to an Andrásfai graph. For rational capacities blow up the graph by an even common denominator, apply that theorem and project the selected integer half into its original fibres. For real capacities approximate within the same supported simplex by rational vectors. Compactness of the half-vectors preserves the bound and capacity conditions in the limit. The pre-existing target statement and real-weight lifting argument are recorded at Git blob 91e595f409f4ba9cf37af138072ae365fb0be60a. [Published Theorem 1.2, *On the local density problem for graphs of given odd-girth*](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

| Occupied sites | Additional F₄ supports | Supports excluded by both targets |
| ---: | ---: | ---: |
| Up to 10 | 0 | 0 |
| 11 | 28 | 0 |
| 12 | 66 | 18 |
| 13 | 48 | 46 |
| 14 | 10 | 39 |
| 15 | 0 | 12 |
| 16 | 0 | 1 |

Every remaining mask contains one of eighteen minimal twelve-site obstructions. Each already contains a certified obstruction to the Vega13 target. The following elementary test excludes all of the infinite Andrásfai family. For F_d place site j at 3j/(3d−1) on the circle of circumference three. Adjacent sites have both oriented circular distances strictly between one and two. Coloring a point by its integer part is proper; orient an edge from color a to a+1 modulo three. The fractional coordinate strictly increases on every directed edge, including an edge from color two to zero. Thus any graph mapping into any F_d has a proper three-coloring with no directed cycle in this orientation.

The verifier explores every proper coloring of each obstruction after fixing its first site's color to zero by cyclic symmetry. The eighteen searches return 258 proper normalized colorings in total. Each has a directed cycle, certified by repeatedly removing the sources of its oriented graph. Finally, all 65,536 masks are checked against the positive maps and the obstructing antichain. The Andrásfai theorem is used here for the non-strict bound on the additional 152 supports.

The same file records a separate conditional implication concerning the remaining masks. Six explicit maps into original support 24542 cover 25 of the 116. A future all-weight degree-free bound on that target would therefore reduce the combined unresolved labeled count to 91. This number is kept outside the unconditional total above.

Run `node verify-vega16-andrasfai-additional.mjs`. The companion certificate lists all ten positive F₄ maps, all eighteen negative masks and coloring counts, plus the six optional physical maps into 24542. The original Vega13 map coverage is verified separately by `node verify-vega16-to-vega13-supports.mjs`.
