# Exact continuation prices after the unique globally optimal 15-point row

The global depth-15 optimizer and its independent strict replay give the unique row

    0 4 5 23 44 55 169 267 462 614 824 1056 1347 1719 2074

with price 154/243; the separate uniqueness receipt is in Depth16StrictIncrease.md. Holding these fifteen entries fixed, a scalar exhaustive search gives the following exact minima. At each depth the extension in the table attains the one-based maximum of a_i/i³, and a separate fixed-price BFS exhausts all branches strictly below it.

| Total length | Rooted price | Attaining extension | Tight rank | Strict frontier sizes starting at rank 15 |
|---:|---:|---|---:|---|
| 16 | 1909/2048 | 3818 | 16 | 1, 0 |
| 17 | 1909/2048 | 3818, 4565 | 16 | 1, 0, 0 |
| 18 | 303/289 | 3818, 5151, 6074 | 17 | 1, 32, 44, 0 |
| 19 | 6379/5832 | 4068, 4815, 6379, 7339 | 18 | 1, 63, 183, 20, 0 |
| 20 | 8967/8000 | 3869, 4778, 6308, 7517, 8967 | 20 | 1, 97, 319, 63, 3, 0 |

The search verifies the unordered triple sums of every prefix directly; when a new x exceeds every existing entry, a hit of x plus any old pair against an old triple, or a hit of 2x plus any old element against an old triple, is the exact insertion obstruction. See FrontierInsertionIff.lean for the generic kernel proof. The receipt lists every value rejected by only the second test at the enumerated prices.

The least possible rank-sixteen entry is 3818, which makes its cost 1909/2048. In contrast, a different 16-point row passed the pinned kernel at 2482/3375, as recorded in Depth16StrictIncrease.md. Therefore **no globally optimal depth-sixteen row extends the unique global depth-fifteen optimizer**. The rooted price remains the same at length seventeen and first exceeds one at length eighteen. These statements concern a prescribed prefix; they do not give global optima at lengths 16–20.

The executable source is verify_optimal15_fixed_minima.mjs and receipts/optimal15-fixed-minima.json is its exact deterministic output. The lower-bound classification in this receipt is a finite native calculation. Kernel receipts for individual depths are recorded separately after those proof modules pass.

Optimal15FirstExtension.lean kernel-proves the exact least entry 3818 for every ambient B3 predicate containing the fifteen entries, verifies the attaining extension and its price, and proves every such 16th coordinate exceeds the unrestricted 16-point upper budget. The exact command and approved axioms appear in receipts/optimal15-first-extension-kernel.json.
