# The five-mark model must have B>19/10, Z>23/50 and less than half its residual on A

At a finite positive support-minimal stationary violation with exactly three generic marks in A and five in B, let Z_A,Z_B be the respective first residual moments and Z=Z_A+Z_B. Then all the following inequalities are necessary:

    18/5 < A < 63/16,     19/10 < B ≤ 2,
    23/50 < Z < 1/2,     Z_A < Z/2 < Z_B.

In particular Z_A>23/150 and Z_B>23/100. These two lower bounds use Z_A≥Z/3 and Z_B>Z/2 respectively. The labels A,B here refer to the large three-mark part and the small five-mark part, independent of local variable names in the finite code.

THREE_MARK_18_5.md and FIVE_SIX_MARK_CAPS.md supply the two A endpoints (the latter gives <63/16 for five opposite marks). FIVE_MARK_SMALL_TWO.md gives B≤2. The Euler bound implies B>117/100 because 1+1/[2(63/16−1)]>117/100. The only new inference is a complete rational exclusion of three closed regions:

1. B≤19/10, with all remaining residual parameters allowed.
2. B≥19/10, Z≤23/50, with the full residual-share range.
3. B≥19/10, Z≥23/50, Z_A/Z≥1/2.

For each exclusion split A at 15/4. Split B at 7/4 in the first region and at 39/20 in the other two. All boxes retain the entire excess-share range [0,1]. The slab boundaries cover the limiting model as well. Each box uses exactly the finite-rank weighted moment and square-cover estimates in THREE_MARK_18_5.md. The resource floors are justified because B≤2 and A≤63/16<9/2 throughout. The rank bound follows from at most seven B vertices.

Run `node verify_five_mark_region.mjs` beside stationary_rectangle_region_verifier.mjs and five_mark_region_certificates.json. The regional verifier exposes the previous exact rectangle routine on the explicitly specified five-dimensional ranges. Its original full-slab entry point is unchanged. The final twelve trees comprise 124,640 nodes, 62,326 leaves and maximum depth 23. All 53,107 inherited rational price leaves passed. Of the 9,219 remaining rectangle leaves, 19 have empty moment intervals and the other 9,200 have strictly negative outward rational upper bounds. The receipt records every region separately. The conclusion restricts the surviving five-mark case to this smaller region and does not assume its later exclusion.
