# W160 residual selector and complementary-pair native receipt

2026-12-09. Reconciles the previously blocked WHNF repair scope; no new checker dispatch or upstream filing. Original mathematical arguments and numerical catalogue are W160 contributors' work. The repaired source is the exact existing branch at 1df8b76d34b59a2497bc994db26b84a490e6d57a, with evidence input 5fea72e026cb2478884322aa310bc4f8d81a6fcd. This closes the local repair obligation only, not the full sparse-half problem or the remaining 1006-cell simplex.

## Verified original native outcome

- [Run 48214485621](https://github.com/tharunekam/math-work/actions/runs/48214485621), job 147998707847, completed success. Original log confirms checkout of the repaired commit and successful exact numerical census/radius comparison followed by native compile and fresh import.
- Artifact 16304325982, w160-residual-selector-neighborhoods, 5,945,126 bytes; downloaded actual ZIP and independently recomputed SHA-256 0f1621ea84c3ad76137b33a27895a864f30c2d0b0559676e5668c9d1ffe1d164, identical to GitHub digest. ZIP CRC test passes.
- Lean 4.33.1, compiler 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. These were read from the downloaded artifact, not inferred from the workflow.
- Six modules including FreshFold have exit 0. Independently recomputed all 18 source, olean and stdout SHA-256 digests from archive bytes and matched the native registered-fold.json. Its SHA-256 is 63bd4ef229abb87c6efb9d9500645401c23859b0f6de559c171b374c6427285a.
- Recomputed Git blob IDs of the five non-wrapper Lean source files from archive bytes; each matches the exact pinned repository source blob fetched independently. No new compilation is asserted here.

| Module | Git blob | SHA-256 source |
|---|---|---|
| W160Mask | 54174baa96d7350e1211bd735a4ec250c4d03a22 | 492602662f06ffc522a258291f1d08c9c26321271801fb4239c9ccc7222d0131 |
| RobustHalf | c8fac9118d96caf34047f879df1807ffba2f99f7 | 2a7be68f00f808d4bf286057c7309d55aa0d8b464d24551447b73370b2e053e7 |
| ResidualSelectors | 55fe6692c96e865006b1b08ab8cbc205fe1f4dfe | ea59db6bf4012870848dfbe9d808d995d8b92bbc74a4112d22e3f85cd3c6a1d0 |
| PairNeighborhood | 2e506caac9f0a53538bba5e48ffac2ab51a8c569 | ae8cd8643a6e50d830818ce400c53d969fbe864d52716998da490282641cbe8e |
| ResidualPairs | 37fe5529810407acac306edff43554329c0faf57 | 0d6bd614e4fc41a4fb1df565d177f2c0243456b8e50fdc614bb9194288481e78 |

The downloaded FreshFold.lean explicitly imports ResidualPairs and checks/prints all eight targets. FreshFold.log equals the receipt's fresh_stdout byte-for-byte as decoded text. The eight exact reports match the original job logs and contain exactly the standard axioms:

```
'W160ResidualSelectors.catalog_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'W160ResidualSelectors.sparse_mask_of_retained_selector' depends on axioms: [propext, Classical.choice, Quot.sound]
'W160ResidualSelectors.uniform_retention_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'W160ResidualSelectors.sparse_mask_in_l1_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'W160PairNeighborhood.sparse_of_combined_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'W160PairNeighborhood.sparse_of_pair_l1' depends on axioms: [propext, Classical.choice, Quot.sound]
'W160ResidualPairs.catalog_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
'W160ResidualPairs.sparse_mask_in_pair_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The terminal pair theorem covers all group : Fin 4, i : Fin 131, and normalized nonnegative real weights w within L1 distance 21/2560 of the sum of the two catalogue half selectors. It produces the original sparse-mask witness with 25 * energy <= 1. The hypotheses and exact theorem names are unchanged. This is a neighborhood theorem, not unrestricted simplex coverage.

## Numerical archive checks

numeric-census.json SHA-256 ae890c04e84da4accf89a9f003a23a215086aff92c523ac05e1800aae96a9e7a: 524 rational centers, 485 distinct selectors, 524 exact extreme-mask optima, 524 distinct complementary pairs, 524 exact pair optima, uniform pair radius 21/2560, uniform single retention margin 19/6400.

radius-comparison.json SHA-256 b89be427676ef348ab2f1b73f1dee676bc5722a2214d5a0355fbf942528edd8a: 24 single-better, 498 pair-better, 2 ties; minimum combined radius 21/2560 at index 110, maximum combined radius 1147/11760. These are original native numerical results, verified by artifact integrity and the successful comparison steps; not new theorem declarations. The prior exact integer comparison and its source are preserved in WHNF-REPAIR.md.

## Handoff

The recoverable elaboration failure is resolved on the exact original repair branch. Owners can integrate the unchanged checked modules with this receipt. No proof byte replacement, no claim of independent full Lean re-execution, no public credit claim, no change to the recorded 991/1006 prior coverage baseline, no root statement review. ZIP bytes were downloaded and examined; the repository preserves these validated hashes and exact axiom reports, not a duplicate binary archive.
