# Global rank 9–11 cubic thresholds

A normalized exact search with both collision tests independently recovered these native finite minima. A strict threshold (p/q) uses the inclusive integer deadline `floor((p*i^3-1)/q)` at one-based rank (i). A feasible equality row uses `floor(p*i^3/q)`. The kernel theorem `FrontierNormalization.empty_iff_zero_seed` permits fixing the first term to zero at identical deadlines.

| Length | Threshold | Strict visited states including the zero seed | First inclusive row found |
| --- | --- | ---: | --- |
| 9 | 278/729 | 7,151 | 0, 2, 8, 21, 45, 54, 122, 194, 278 |
| 10 | 215/512 | 44,218 | 0, 2, 5, 14, 34, 47, 143, 215, 303, 406 |
| 11 | 119/256 | 382,277 | 0, 1, 7, 29, 38, 55, 144, 238, 311, 451, 607 |

All strict searches finished without a surviving row. A second, complete inclusive enumeration visited 7,152, 44,943, 392,692 states at ranks 9, 10, and 11 respectively, including the zero seed. Each search returned exactly the row shown in the table. The earlier inclusive run stopped when it found its first witness. Both the full inclusive profiles and all their surviving rows appear in `receipts/global-inclusive-ranks-9-11.json`.

The generic Lean result `FrontierExtremizer.first_eq_zero` shows that every genuinely minimizing row starts with zero, since subtracting a positive first term would strictly improve every coordinate. `FrontierExtremizer.forced_coordinate` identifies the exact value at a unique arithmetically possible equality rank. All three displayed upper witnesses have pinned kernel checks. `GlobalRank9.sharp` also has a kernel-checked universal lower bound at rank 9. The larger lower-bound replays are partitioned into independent modules. The uniqueness counts reported here are native enumeration results.
