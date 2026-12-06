# All ordinary tetrahedron-free extremizers on sixteen vertices

There are exactly 958 isomorphism classes with 335 ordinary triples. The adjacent ordinary336-exclusion computation establishes 335 as the maximum. This enumeration starts from the complete fourteen- and fifteen-vertex predecessor rosters and recovers the historical Markström catalogue.

Deleting a vertex of minimum degree maximizes the number of surviving triples. On sixteen vertices with 335 triples, the average deletion has 13 × 335 / 16 triples, so a maximum deletion has 273, 274 or 275. A 273-edge fifteen-set has a maximum deletion of size 219 or 220. In every extension the search requires the restored vertex to have minimum degree. This includes at least one labelling of every eligible family at each step.

| Fifteen-vertex parents | Parent classes | Labelled 335-edge children | Sixteen-vertex classes |
|---|---:|---:|---:|
| 275 edges | 8 | 2,523 | 106 |
| 274 edges | 280 | 2,364 | 504 |
| 273 edges with a 220-edge maximum deletion | 16,360 | 2,939 | 348 |
| 273 edges with a 219-edge maximum deletion | 7,352 | 69 | 29 |

The first three sets of sixteen-vertex classes are disjoint. The 29 classes of the last stratum also occur in the 348-class stratum because a single sixteen-set may have several maximum fifteen-vertex deletions. All 7,895 generated children have explicit isomorphisms to historical representatives. For each child the checker tests the permutation against all 560 triple indicators. It also verifies that the 958 representatives are pairwise nonisomorphic and that every representative has a generated preimage.

Run `python3 verify_high.py`, `python3 verify_via220.py` and `python3 verify_final.py`. The first two record the high-parent runs and the 87,864 labelled lifts at 273 from the 286 fourteen-vertex maximizers. The last tests the remaining 7,352 parents in 196,198,973 search nodes. Their data come from ordinary273-generation, whose source reconstruction covers all 34,458 size-219 and 286 size-220 fourteen-vertex parents. These receipts use native exhaustive search.
