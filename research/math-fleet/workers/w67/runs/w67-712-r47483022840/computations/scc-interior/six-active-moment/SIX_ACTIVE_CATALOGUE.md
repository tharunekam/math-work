# Six strictly active vertices in a bipartite orientation

The five-active exclusions imply that a support-minimal stationary counterexample to the coefficient-eight square-cover inequality has at least six strictly active vertices. Every vertex, including every strictly active vertex, receives an arc from a strictly active vertex. In a bipartite tournament this forces at least two strictly active vertices on each side. With six active vertices the unordered side sizes are \(2,4\) or \(3,3\).

Encode an orientation on parts of sizes \(m,n\) by the integer whose \(in+j\) bit is one precisely when left vertex \(i\) points to right vertex \(j\). Test positive active indegree at every vertex, and identify matrices by independent permutations of the rows and columns. For equal parts also identify the transpose of the complemented matrix. Each class is named by its least encoded word. This leaves 50 labeled two-by-four and 174 labeled three-by-three orientations.

For each representative, enumerate the triples containing a directed two-edge path. An inclusion-minimal family of missing triples hitting every alternating directed square can only contain these path triples. Restrict its choices to the active support and retain the masks meeting every alternating active square. Some retained masks may fail additional geometric or stationary constraints.

| Active split | Orientation word | Labeled orientations | Eligible triples | Directed squares | Complete face masks |
| --- | --- | --- | --- | --- | --- |
| 2 × 4 | 30 | 8 | 10 | 3 | 855 |
| 2 × 4 | 60 | 6 | 12 | 4 | 3217 |
| 2 × 4 | 61 | 24 | 10 | 2 | 904 |
| 2 × 4 | 123 | 12 | 8 | 1 | 240 |
| 3 × 3 | 14 | 36 | 10 | 2 | 904 |
| 3 × 3 | 29 | 36 | 10 | 1 | 960 |
| 3 × 3 | 78 | 18 | 12 | 4 | 3217 |
| 3 × 3 | 84 | 12 | 12 | 3 | 3375 |
| 3 × 3 | 85 | 72 | 12 | 3 | 3404 |

The 17,076 masks total the independently labeled face families across the nine chosen orientation representatives. The count does not quotient the face masks by the stabilizer of each representative.

Run \(\texttt{node verify_six_active_catalogue.mjs}\) with the JSON in this directory. The submitted verifier builds classes by deleting entire relabeling orbits from the admissible labeled matrices. It constructs path faces and squares by walking directed arcs. The separate discovery program assigned a least canonical word to every labeled matrix and tested the orientations of each unordered four-set. Both programs recover every representative, labeled multiplicity, face ordering, square mask and family count exactly. This packet records a finite catalogue. It makes no exclusion claim for these nine active orientations.
