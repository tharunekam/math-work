# Independent full-line replay of the remaining four-deletion exclusions

The complete saturated-parent four-deletion theorem is recorded at 52ab559a923e59198d29584e66bcb3344de1f90a. This follow-up closes the independent replay obligation for parents 0 and 1. Conditional scope and prerequisites are unchanged; the registered MO 460505 existential statement is not settled.

The new verifier differs from b52c1031ade2f0dfefe17e7dbbccfd7c9a26579a only in using the efficient first-set-bit routine and increasing rather than decreasing color order. It constructs the orbit points by successive action and enumerates every projective line once, including the ineligible points. Its exact dual coefficients are computed by successive action, while the pair-based implementation at 05582e0359b82596cf7f2000d8345b601a91502c uses the direct binomial formula, both for orbit points and coefficient evaluation. The fast full-line traversal uses the same increasing order as the pair implementation, enabling an exact comparison of all aggregate node counts, not just the final exclusion.

All six commands below completed with exit 0. No cutoff was applied.

```
g++ -O3 -std=c++17 verify-fourteen-all-parents-line-fast.cpp -o line-fast
./line-fast 1
./line-fast 0 0 100
./line-fast 0 100 1000
./line-fast 0 1000 3060
./line-fast 1 50 300
./line-fast 1 300 3060
```

Exact output:
```
parent 1 interval 0 3060 rows 3060 nodes 4094539 cutnodes 85461 leaves 0 minC 136 maxC 144
parent 0 interval 0 100 rows 100 nodes 471152 cutnodes 13202 leaves 0 minC 160 maxC 164
parent 0 interval 100 1000 rows 900 nodes 3760372 cutnodes 68255 leaves 0 minC 160 maxC 164
parent 0 interval 1000 3060 rows 2060 nodes 9152406 cutnodes 108992 leaves 0 minC 162 maxC 166
parent 1 interval 50 300 rows 250 nodes 316474 cutnodes 9253 leaves 0 minC 136 maxC 142
parent 1 interval 300 3060 rows 2760 nodes 3705805 cutnodes 73497 leaves 0 minC 136 maxC 144
```

All five matched pair-based intervals agree exactly, including numbers of nodes and cut-pruned nodes. The full parent-1 execution overlaps its last two intervals solely for independent comparison and does not count as additional mathematical coverage. Every one of the six saturated parents' 3060 four-deletion choices now has an independently replayed exclusion. This comprises 18,360 physical rows, not a count of distinct isomorphism classes. The search algorithms share a greedy-color proof of the clique upper bound; the physical geometry generators and cut evaluation paths are independent.

Published fast-line source commit 7bb43e8b18cbad2288e5a2210b1115708ed3ed37; Git blob 56fd0dad428f1c8a5d6bc3272b718557821539bd, SHA256 c15a146ed44f30eb0f613e803b2955be6c10b9b98f020c765c29c3443ebce220. Remote readback matches executed bytes. Compiler GCC 14.2.0 (Debian 14.2.0-19).

The next mathematical obligation in this lane is the exact catalogue of fourteen-label invariant sections **not contained in any saturated parent**. A surviving necessary configuration is not a geometry. No signed Bose search interval or other worker claim was modified. No Lean kernel verdict or upstream root submission is asserted.
