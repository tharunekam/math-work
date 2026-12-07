# Four regular weights on the physical Vega graph of index three

The four induced variants of the original 16-vertex Vega graph have explicit positive regular weight vectors, forced by the stated Grötzsch marking and equality hypotheses. Their edge energies below count each unordered edge once. The minimum is over all real vectors in the capacity box of total one half.

| Original support, with bit 0 the first physical vertex | Sites | Class edges | Weighted degree / total | Exact sparse-half minimum | Entire real minimizing locus |
|---|---:|---:|---:|---:|---|
| 32735 (also 32766, 49119, 49150) |14|32| \(19/56\) | \(27/1568\) | Two disjoint segments |
| 65503 (also 65534) |15|36| \(20/59\) | \(63/3481\) | Two disjoint four-edge cycles |
| 32767 (also 49151) |15|37| \(20/59\) | \(121/6962\) | Four isolated points |
| 65535 (full graph) |16|41| \(21/62\) | \(35/1922\) | Four disjoint segments |

For the full graph, in original physical order the integer weights are
\[
(1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1).
\]
They sum to 62. Every vertex has neighbor weight exactly 21. The optimal half has weight 31 and unordered edge energy 70 in integer units. The four disjoint minimizing segments all vary only coordinates 10 and 13. For example, take all the classes in physical bit mask 3384 and four units of vertex 13. This attains 70. The endpoint calculation checks 68,864 distinct feasible box vertices; exactly eight minimize.

## Two further definitions of sharp equality cases

The first two rows are forced by an arbitrary opposite pair or consecutive triple of occupied directions, respectively, at the maximum possible degree ratios; see [Sharp-hard-boundary-graphs.md](Sharp-hard-boundary-graphs.md). The last two rows have a stronger physical hypothesis. Use actual hard representatives in directions 0 and 2, also direction 1 in the triple case. Require an actual adjacency from the direction-0 hard representative to a vertex of profile 532, and another from the direction-2 representative to a vertex of profile 265. This specification is invariant under the simultaneous reflection of the marks and conditions.

Given both observed adjacencies, the sharp minimum-degree ceiling is \(20/59\) for the opposite pair and \(21/62\) for the consecutive triple. A single nonnegative integer score certificate per case gives the bounds, using the disjoint-neighborhood union row for each observed edge and the ordinary marked and hard-witness rows. Both bounds are attained. At equality all row coefficients are positive, and the entire tight profile support has a unique class-size vector. The doubled-row determinants are \(-163{,}840\) and \(344{,}064\).

There are initially four classes with surplus disjoint-neighbor capacity. Every edge to a class without surplus is forced. Classes 532 and 1034 must both be completely joined to class 417; this forbids their mutual edge. Classes 265 and 1042 similarly see class 676 in full and cannot be joined. After these two deletions the available degree at every class equals the required degree. All remaining permitted pairs, including 265 with 532, must therefore be completely joined. Direct substitution verifies every original marked incidence and both asserted physical edges. Thus every equality graph is precisely an integer scaling of the reported complete blow-up.

The 37-edge model has 45,338 distinct half-box endpoints, four of which minimize. The normalized minimum is \(242/(4\cdot59^2)\). All four choices are isolated. For the 41-edge model the corresponding doubled-coordinate minimum is \(280/(4\cdot62^2)\). The real-locus test first excludes adjacent strictly fractional coordinates by two-coordinate strict concavity, then finds all minimal faces with equal marginal slopes at their free independent coordinates.

## Binding to the original vertex order

The source of the adjacency is `physicalAdj()` in `notes/higher-vega/capacity-price-cones/generate-price-forest.mjs` at immutable worker commit `45510bb21977e73aa4b4d23fec9efdfa7941b35f`, Git blob `5ae3303e55e32b94f9fd02c9b7750046b0d74051`. The verifier contains that function verbatim. For each of the four class graphs it runs an adjacency-preserving bijection search on every physical subset of the appropriate cardinality. This produces exactly the support masks displayed above. It then transfers the class masses into the original order and recomputes every allowed weighted degree, half endpoint and minimizing face.

Run `node verify-double-neighbor.mjs` for the two conditional degree models and their real-half calculations. Run `node verify-original-vega-regular.mjs` for all nine matching physical supports across the four cases, the original physical weight vectors and the independent reordered half enumeration. The complete exact outputs are in `double-neighbor-models.json` and `original-vega-regular-models.json`. All fourteen- and fifteen-site calculations impose zero capacity on omitted original vertices.
