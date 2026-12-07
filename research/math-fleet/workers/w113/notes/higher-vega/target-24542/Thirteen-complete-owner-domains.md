# Thirteen complete maximum-independent-set domains on the original twelve sites of 24542

Let the physical weight vector be any probability vector supported on {1,2,3,4,6,7,8,9,10,11,12,14} in the original sixteen-site Vega graph. Suppose any one of the following is a maximum-weight independent set. Then there is a vector y with 0 ≤ y ≤ w coordinatewise and total mass 1/2 whose unordered edge energy is at most 1/50.

| Maximum independent set | Physical exceptional price domains covered |
| --- | ---: |
| {1, 2, 3, 10} | 6 of 6 |
| {2, 3, 4, 10} | 6 of 6 |
| {3, 4, 8, 11} | 6 of 6 |
| {4, 6, 8, 11} | 14 of 14 |
| {6, 7, 8, 11} | 4 of 4 |
| {1, 2, 9, 12} | 6 of 6 |
| {1, 7, 9, 12} | 14 of 14 |
| {6, 7, 9, 12} | 4 of 4 |
| {8, 10, 12} | 3 of 3 |
| {1, 2, 3, 14} | 15 of 15 |
| {2, 3, 4, 14} | 15 of 15 |
| {1, 7, 9, 14} | 9 of 9 |
| {4, 6, 11, 14} | 9 of 9 |

The frozen data commit is 169a207e35c528be3f24a742ba9f80ceea87d8b2. The included portfolios cover 81/94 orbit representatives and 157/179 physical exceptional price domains. They use 484 positive leaves and 2,768 nonzero policies, with 13,842,379 exact polarized comparisons. These counts include only whole cones. The index records every uncovered orbit and both the covered and total exceptions for all 19 owners. A complete maximum-owner domain includes all the closed exceptional cones associated to that owner and the elementary price cases in the preceding reduction.

For ties, perturb a given point slightly toward the uniform distribution on the chosen maximal independent set. Its mass then strictly exceeds that of every other maximal independent set. For independence ratio below 2/5 one may next make an arbitrarily small generic positive perturbation preserving this inequality. Outside a finite union of comparison hyperplanes, the strict price forest either provides a half directly or places the resulting point in one of the owner's exceptional cones. The endpoint on every such cone admits a physical half by the exact portfolios. Compactness of the box [0,1]^{12} gives a convergent subsequence of these halves when the perturbations tend to zero. Its limit is feasible with the same energy bound by continuity. At independence ratio at least 2/5 use the weighted sparse-half consequence of Razborov's result. This reasoning applies at vanishing weights as well as positive ones.

Reproduce the physical aggregation with `node replay_all_24542.mjs` at this frozen input. The replay reconstructs each forest orbit, all graph automorphisms and the deduplicated physical exceptions. It validates both previous packets and every checkpoint against the original polarized inequalities. A partial tree contributes zero whole cones to the result. The `--require-complete` option enforces all 94 orbits for any later unrestricted claim. The script is intended to reflect the checkout on which it runs.

[Exact frozen coverage](coverage-81.json)
