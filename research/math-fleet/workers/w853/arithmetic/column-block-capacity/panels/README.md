# Transpositions at orders 22 through 69

Every one of the 6104 transpositions of positive distance labels a<b in these orders satisfying 20 n² ≤ 2000 (b−a)² ≤ 55 n² was checked twice. All achieve per A/(per D exp(q/256)) strictly greater than one. Here q=2(b−a)²/n². The least certified lower bound, rounded down in billionths, is 1016266553/1000000000. A panel contains every eligible pair for its order and a complete list of integer column weights for each pair. The fixed zero diagonal is preserved.

Run `node verify-panels.js` from the parent directory. It independently enumerates all expected swaps, checks duplicates and omitted cases, reads the exact natural permanent, and recomputes the integer marginals, feasible repair, rational loss and final lower bound using the supplied weights. The comparison holds for this family without restricting any analytic interpolation or Monte Carlo approximation. The unrestricted intermediate orders remain a separate problem.
