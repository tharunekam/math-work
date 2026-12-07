# Reproducing and extending the physical portfolio search

The acceptance test is `replay-positive-cones.mjs`. The search helpers can use floating-point optimization to discover candidate weights. Every recorded positive is checked separately with integer arithmetic.

Use `node search-price-portfolios.mjs <orbit> <depth> <iterations> <output.json>` for a bounded local search on an original 22526 cone, or append `--resume` to reopen only its pending subregions. The orbit identifier is 4096*I+U from the original price forest. The optional flag `--split-root` begins directly with a genuine capacity hyperplane split. The tool writes the actual complete positive leaves and its remaining frontier. Its exit code is 2 when regions remain pending; it does not run any native formal proof or upload files. A 20-ray direct smoke certificate passed all 210 polarized inequalities.

The two game modules can also be imported on 24542 and any of the other twelve-site original support polytopes. Pass original 16-site bit-mask adjacency and a polytope object with `sites` and unnormalized primitive `vertices`.

* `solveIndependentPriceCone(adjacency, poly, {iterations: 120})` from independent-price-game.mjs registers greedy selectors on feasible disjoint independent pairs. Its nonnegative rationalization directly checks all physical polarizations in the returned positive.
* `solveDiagonalPriceCone(adjacency, poly, {palette: 'independent',iterations: 100})` from diagonal-price-game.mjs accepts a genuine diagonally dominant gap matrix, which can have negative individual mixed coefficients. The alternative palette setting `physical` allows separate original boxed endpoints at the different corners. The low-level methods `starGame` and `rationalStar` are exported from the same module.

For each center i, the diagonal solver adds constraints (F_ii+Σ_{j∈J}F_ij)/(1+|J|)≤1 as needed. At a proposed mixture, sort the positive mixed excesses F_ij−1; the largest violating normalized prefix gives a separating linear constraint. Absence of a violation for every center is the negative-part diagonal-dominance condition. Its actual source regression on cone owner 668 with eligible mask 3 is identified by the original forest row and the 515-ray size; the exact physical receipt is in diagonal-game-smoke.json.
