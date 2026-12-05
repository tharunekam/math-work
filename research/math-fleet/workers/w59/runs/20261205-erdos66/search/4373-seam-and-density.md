# The first missing row of the 4,373 witness

The 346-element certificate at `intermediate/horizon-4373.json` meets the prescribed representation bounds through 4,372. Extending it through 4,373 requires at least seven membership changes at indices below 4,373. Arbitrarily many changes at later indices still obey this lower bound.

Twenty disjoint unordered pairs of old summands add to 4,373. This gives 40 ordered representations where the upper bound is 32. Any repair must delete one endpoint from at least four of the twenty pairs. If an endpoint x is removed, every old row n below 4,373 whose lower bound would then fail must gain a new representation. The checker lists all these requirements separately for every endpoint. A new pair that repairs such a row uses either one inserted point z with an original partner, the diagonal z+z, or two distinct inserted points z+w. Keeping all original partners available in this necessary test permits additional candidates.

With no insertion, at most one of the twenty pairs has a deletable endpoint passing the test. With any one insertion, the maximum is three. Thus any repair with at most six changes must use exactly two insertions and four removals from different reflected pairs. Among all 8,106,351 unordered pairs of absent positions, 1,127 allow an eligible endpoint in at least four reflected pairs. They give 1,227 distinct candidate six-edit repairs. Expanding the integer convolution after each signed edit rejects every candidate, even if the lower bound on row 4,373 is omitted. The minimum total distance from these relaxed row constraints is six. This argument proves a lower bound of seven edits and does not assert that seven suffice.

Adding two to **every** old summand gives a different 346-element certificate through 4,376. Its ordered count at n equals the old count at n−4. Below the shifted first row and across the octave boundaries, the shifted set still meets the applicable bounds. Full direct enumeration and carry-free polynomial squaring verify the resulting file.

## Density tests on the archived cohort

The cohort at work-branch commit `ce614cae636650d569bfd0890844100803aee7c6` contains 30 files with 29 distinct content digests. For every one of them the cumulative count of selected points through each t<h is compatible with the necessary inequalities

    Σ_{n≤t} L(n) ≤ |A ∩ [0,t]|² ≤ Σ_{n≤2t} U(n).

Here L and U are the row bounds, with the actual fixed counts used below 64. The inequalities follow by summing ordered pairs.

For a fixed initial segment S⊂[0,h), the possible counts at each single n in [h,2h) are precisely

    r_S(n), r_S(n)+2, …, r_S(n)+2|S∩[0,n−h]|.

Two new summands cannot add to n, and each eligible old summand has a different possible new partner. Although the total-density tests pass throughout the cohort, 28 files have an individual future row for which this range misses the band. The 512 and 1,024 files survive the individual row tests. Passing these tests does not establish simultaneous extendability; the original 512 file already has a separate, exact joint obstruction by row 552.

From the search directory the two independent calculations can be repeated with

    python verify_seam_edits.py intermediate/horizon-4373.json
    python frozen_prefix_audit.py . --replay frozen-prefix-audit.json

The first command checks all previously certified rows as well as the edit obstruction. The second uses the exact saved file list so later improvements do not alter the comparison.
