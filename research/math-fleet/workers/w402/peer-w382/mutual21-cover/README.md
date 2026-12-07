# Integral cover lower bound for the two 21-point halves

Every integral cover of the 4,433 rows in the pinned W382 input uses at least 27 of the 337 physical crossing progressions. Each row stores two masks with the right half reflected. Columns are indexed from zero by increasing step and then increasing start. Column 306 is `(14,25)`, column 333 is `(5,28)` and column 6 is `(37,4)`.

At a leaf give row r its nonnegative integer weight w(r). Each progression receives the sum of weights of its incident rows. Any cover collects at least the sum of all row weights, counting a covered row once or more. Subtract the total weight of every column fixed present in this branch. Every further selected column contributes at most the maximum weight C among the remaining eligible columns. In each of the four leaves the residual weight exceeds (26 minus the number fixed present) times C. The three binary splits exhaust all possibilities. All four comparisons use exact integers.

Run `node verify.mjs /path/to/crossing-residuals21.tsv`. The verifier checks the physical population, reflection, input SHA-256, incidence count, all positive weights, every branch and all four strict inequalities. The optimizing linear program supplied possible weights. The verifier uses no solver. This is a lower bound on the number of crossing progressions needed for this particular finite cover formulation.

A second exhaustive certificate improves the lower bound to 28. It uses 18 leaves, 35 nodes and at most six binary decisions along any branch. Run `node verify.mjs /path/to/crossing-residuals21.tsv lower28.json` to check the stronger file. Each leaf now excludes a cover of size 27 by a strict integer comparison.

The `lower29.json` certificate raises the lower bound to 29 with 143 binary-tree nodes and 72 exact leaves, of maximum depth nine. The same verifier accepts its filename as the second argument.

For a small kernel input, `lower27-small.json` proves 27 using only row weights at most 128 and column capacities 130, 184, 128 and 230 in DFS order. The branch tests are identical to the first 27 certificate. Reoptimizing the weights on each of its four leaves and scaling them down gives small natural inequalities that the same raw-mask verifier checks.
