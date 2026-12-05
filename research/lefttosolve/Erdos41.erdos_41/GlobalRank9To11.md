# Global rank 9–11 cubic thresholds

A normalized exact search with both collision tests independently recovered these native finite minima. A strict threshold (p/q) uses the inclusive integer deadline `floor((p*i^3-1)/q)` at one-based rank (i). A feasible equality row uses `floor(p*i^3/q)`. The kernel theorem `FrontierNormalization.empty_iff_zero_seed` permits fixing the first term to zero at identical deadlines.

| Length | Threshold | Strict visited states including the zero seed | First inclusive row found |
| --- | --- | ---: | --- |
| 9 | 278/729 | 7,151 | 0, 2, 8, 21, 45, 54, 122, 194, 278 |
| 10 | 215/512 | 44,218 | 0, 2, 5, 14, 34, 47, 143, 215, 303, 406 |
| 11 | 119/256 | 382,277 | 0, 1, 7, 29, 38, 55, 144, 238, 311, 451, 607 |

All strict searches finished without a surviving row. The inclusive searches stop at the first surviving row. They do not establish uniqueness. A new shared module translates any kernel-confirmed strict emptiness computation into the lower bound for every increasing B₃ row, including rows whose first entry is positive. Concrete Lean replays are in progress; this note records independently enumerated search evidence.
