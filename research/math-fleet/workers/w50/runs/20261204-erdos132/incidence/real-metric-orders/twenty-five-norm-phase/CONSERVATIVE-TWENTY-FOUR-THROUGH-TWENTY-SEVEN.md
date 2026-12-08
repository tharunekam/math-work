# Conservative regrade of 24 through 27 extras

This regrade restores the stable F25 conclusion for all digit multiplicities for t=24,25,26,27. Together with the previously sound 0≤t≤23 proofs, the continuous established range is now **0≤t≤27**. The field hypotheses of the original packets still apply. This supersedes the aggregate conditional label for this range in EIGHT-DISTANCE-SCOPE-CORRECTION.md. No unrestricted eight-distance size bound is used below.

First run the diameter and support filters with --g7; g(7)=16 is the published theorem and the next bound from the diameter-cover recurrence is 33. For s=2,4 use the established universal two-colour bank theorem. For s=3,5 run low-support-cross-spectra.mjs on ALL conservative inputs, retain every residual placement, and pass its weights to classified-inner-spectra.mjs with --g7. The third number per support counts placements left by the first step, before the final spectrum grade.

| t | s=3 placements, residual | s=5 placements, residual | Residual profiles after the conservative spectrum grade |
|---:|---:|---:|---:|
|24|436, 37|64 075, 325|0|
|25|540, 45|93 005, 481|0|
|26|600, 39|114 125, 865|0|
|27|676, 37|143 275, 1 015|0|

For s≥6, compare the conservative filtered list with the recorded historical input list. Reusing an already-processed weight profile amounts only to reusing its unconditional cross-incidence terminal grade. At t=24,25,26,27 the conservative filters add 23,34,54,75 profiles, respectively, at s≥6. Every newly admitted profile has a unique digit of at least twenty sites. Apply outside-pin-bank-caps.mjs to them, then outside-pin-product.mjs. The complete additional terminal counts are:

| t | s=6 profiles, exact placements | s=7 profiles, exact placements | All additional survivors |
|---:|---:|---:|---:|
|24|0, 0|2, 151 550|0|
|25|1, 5 070|6, 442 526|0|
|26|6, 122 694|9, 763 812|0|
|27|15, 330 564|10, 918 393|0|

The baseline high-support terminal grades for t=24–27 are the weighted cross checks in TWENTY-FOUR-TWENTY-FIVE-EXTRAS.md and TWENTY-SIX-TWENTY-SEVEN-EXTRAS.md. Their diameter/pin/triangle proofs use the digit sizes and the true pair quotas only. The 329 t=27 placements formerly requiring a second pass have the specific pattern of twelve short triangles and one rhombus; their zero-slack four-/five-hue bank test is independent of g(8). Pure matchings use the earlier independent chart grades. Historical reasons given for some two-digit profiles (such as the 21-point eight-distance deletion) are superseded by the general two-digit theorem.
