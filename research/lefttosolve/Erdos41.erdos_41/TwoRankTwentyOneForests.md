# Two unrestricted-price witnesses and their rank-21 extensions

Fix the strict rank-21 search threshold $5284/4913$. For each base below, increasing rank-indexed rows are required to satisfy $4913a_i<5284i^3$ at every rank through 21. Native exhaustive search gives no extension for either entire nine-site base.

| Prescribed initial coordinates | Admissible tenth coordinates | Nodes summed over all tenth subtrees | Candidates passing the single-site discrepancy filter |
|---|---:|---:|---:|
| 0, 3, 8, 26, 43, 107, 161, 267, 568 | 110 | 76,381,528 | 83,029,057 |
| 0, 3, 8, 26, 43, 107, 210, 375, 506 | 71 | 33,393,517 | 36,357,226 |

The first base extends to the rank-20 witness of price $1111/1125$. The second extends to the rank-19 witness of price $4539/4913$. The search covers every admissible tenth site, including the old witness's tenth site. Both give a rooted lower bound on rank-21 minimax at the stated threshold. The unrestricted rank-21 upper bound still comes from a different family.

The pinned subtree inputs and numerical receipts are all available together at commit 234b0b5983216ffd7bc0f23a672a532cd8c35ab2. Run `node verify_two_rank21_forests.cjs .` in this directory. The verifier independently reconstructs both sets of admissible tenth coordinates by direct enumeration of unordered triple sums and rejects duplicates, missing branches, mismatched thresholds, or a recorded strict witness. It verifies the counters from the native subtree search. The deeper exhaustive traversals use moving_signed_deadline_search.js. This audit is native; a Lean proof of every traversed subtree is a separate task.
