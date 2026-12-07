# Smallest selection of nine-site charts

Exactly eleven of the 470 designated nine-site patterns suffice to cover the 323 represented similarity classes. The selection 21, 108, 142, 196, 292, 340, 365, 477, 518 and 553 covers all 322 triangular models. Pattern 331 covers the centered regular dodecagon. The file compact-nine-core-cover.json records an explicit permutation of all thirteen sites and an injection of the nine-core palette for each representative.

Two independent enumerations give the same 470-by-325 incidence relation. The forward calculation adds four points to each nine-site chart. The reverse calculation tries all 715 unordered four-vertex deletions in each fixed thirteen-site representative. Among 232,375 nine-subsets it finds 49,467 with at most six distinct labels. Exactly 43,557 are isomorphic to one of the 470 designated patterns. Vertex and label permutations for every positive isomorphism preserve the entire 36-edge table. All rows agree exactly with optimal-case-incidences.jsonl.

The shorter certificate in optimal-small-weights.json gives total weight 334 on 45 triangular models and maximum row weight 37. It excludes nine triangular rows since 9·37=333. Every one of the 470 row loads is recorded. The direct Lean decision pages use these smaller integers.

The original lower bound uses the nonnegative integer weights on 49 triangular models in optimal-core-cover.json. Their sum is 9,070,174. Any single candidate nine-core covers models of total weight at most 999,999. Nine candidate cores can therefore cover weight at most 8,999,991. At least ten cores are needed for the triangular models. The nine patterns that occur in the centered dodecagon occur in no triangular model, so one further chart is necessary for all 323 models.

Run `node verify-optimal-cover.mjs` for the independent reverse census and the exact weighted lower bound. Numerical linear optimization helped to discover the weights. The verifier uses only nonnegative integer addition and comparison to test their validity.
