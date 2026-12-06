# Ordinary sixteen-vertex extremizers with a dense deletion

The maximum-deletion census at 335 triples has three cases. Deleting the minimum-degree vertex maximizes the surviving edge count. Its value is at least ceil(13 × 335 / 16) = 273, and the fifteen-vertex maximum is 275. Each augmentation enumerated here requires the restored point to have minimum degree.

* From the complete 280 representatives at 274, the search found 2,364 labelled children, which map to 504 ordinary isomorphism classes.
* From the complete eight representatives at 275, it found 2,523 labelled children, which map to 106 classes.

Together these cover 610 distinct sixteen-vertex isomorphism classes. For each generated child the matcher constructs an explicit permutation and checks all 560 triple indicators. The reference roster is also checked for duplicate classes. The reference catalogue supplies names for the outputs. Exhaustiveness for these two cases follows from the parent rosters and the augmentations.

Run `python3 verify_high.py` to reproduce the counts and permutation digests. The C enumerator and parent inputs are in the adjacent ordinary336-exclusion directory. Neither high-parent run assumes that 958 is the complete final roster. The 273-parent case is still pending. Its maximum fourteen-vertex deletion has 219 or 220 triples because ceil(12 × 273 / 15) = 219.

## Maximum fifteen-deletion 273 with a 220-edge predecessor

Starting from all 286 ordinary fourteen-vertex extremizers gives 87,864 labelled children at 273 edges. Quotienting these by explicit vertex permutations gives 16,360 classes. Their 335-edge extensions yield 2,939 labelled children, mapping to 348 sixteen-vertex classes. The generated classes are disjoint from the high-parent sets. All 958 historical representatives now have explicit construction preimages across these three strata.

Run `python3 verify_via220.py` to reproduce both extension stages, the complete intermediate quotient and the permutation audit. A candidate outside the historical list would have to occur via a 273-edge fifteen-vertex parent whose own maximum deletion is 219. That exclusion is still needed for an independent completeness proof of the sixteen-vertex roster.
