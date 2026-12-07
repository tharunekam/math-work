# Marked pair codegrees on seventeen vertices

Let P(17,c) be the maximum number of triples in an ordinary tetrahedron-free 3-graph with a specified pair of codegree exactly c. All sixteen lower endpoints below have complete labelled witnesses. Exactly twelve upper endpoints are attained in this certificate. The first four columns each have one possible improvement of one edge.

| c | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| lower |400|401|402|403|404|405|405|405|405|405|405|405|404|402|399|395|
| upper |401|402|403|404|404|405|405|405|405|405|405|405|404|402|399|395|

The complete 2,028-family ordinary maximum catalogue has 405 edges. Its 275,808 pair codegrees range from five through eleven, and every intermediate value occurs. The unconditional maximum and catalogue are in computations/seventeen/extremal-arcs (tree baa40fdd9b3469f32efbe10f3ade9b534a54782a). The complete pair scan and histogram are in computations/seventeen/405-codegrees (tree 736940f3c04c787115b25363f1ab522675e23716). Deleting 5−c marked triples from a 405-edge graph with a pair of codegree five proves the lower bounds through c=4. The 401 uncovered-pair ceiling at seventeen gives 401+c as an upper bound for all c, by deleting every marked triple. Its dependency Z16=330 and the deletion argument are recorded in EXACT-SIXTEEN.md, blob bb2717db300c3301410bf19ceb6d62054ea9a5ae. In particular c=4 gives exactly 404 via the five-minimum pair scan.

For c=12 the 404-edge clone construction at tree 72d999922c10543660d8d85915f51d683f626e20 meets the 405-exclusion. For c=13, the marked deletion calculation and 402-edge witness are archived in verification/replay/exact-codegrees-16-17.json, blob 43b42b00aea3f0bf84f152aa932efe8640dc7292 (commit 184b7dc46e0e4978fb7759d7cfdd93c05d7ce8f0). The c=14 upper/lower certificate is computations/prescribed-seventeen/mark14 (tree 6c55da581691e502cc60f85dc6a34904feb3d36c). For c=15 the two roots meet each of the fifteen old vertices. The old 15-set has at most 275 triples and its 105 pairs each occur at most once with a root. Therefore E≤275+105+15=395. The supplied example colours every pair on E275 class zero using the first row of colour blob 151be98dad70978e383dd8e901ce50945c74d4c6, with old class 0 from blob 30ed884ef24c8f95d9d9dcfa35dcf0fa00b55601.

Run node verify.cjs. Each triple in witnesses.json is a positive integer vertex mask with three set bits (labels 0 through 16). The verifier recomputes ordinary size and the marked pair degree, and checks all 2,380 four-subsets of each witness. The four one-edge intervals remain explicit in receipt.json.
