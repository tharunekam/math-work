# W160: per-half deficit thresholds and native transfer receipt

Scope: continuation of PR #813, not a new registered statement or a whole-cell coverage claim. Original graph, reference pairs, rounding, and catalogue attribution are unchanged from README.md.

## Mathematical improvement

Use the already kernel-accepted `of_deficit_spread` with each reference half t separately. Write e_t=Q(t), S_t=M_t-L_t >= 0, d_t=1/2-sum min(t_i,w_i). For each usable half choose a nonnegative threshold a_t with e_t+2 S_t a_t+a_t^2 <= 1/25. Then d_t <= a_t guarantees a feasible sparse half, since the polynomial is monotone on nonnegative arguments. For a half with e_t>1/25 set a_t=0 and mark it unusable. At least one half must be usable (the exact catalogue checks this).

If both halves are usable and both fail the threshold test, then d_u>a_u and d_v>a_v. If only one is usable and fails, its deficit is strictly greater than its threshold and the other deficit is nonnegative. In either case d_u+d_v>a_u+a_v. The original complementary-pair deficit inequality gives d_u+d_v<=||u+v-w||_1/2. Thus every w of distance at most 2(a_u+a_v) admits a sparse half, and the previously checked rounding lemma gives the sparse-mask witness. This improves on using a single maximum spread and averaging the two energies, especially when the energies are unequal. No assumption on independence mass is needed.

For the 524 original pairs, use denominator K=1,000,000 for a_t. Given integer half entries with common denominator n, ordered integer energy E, and spread S0, test q=K a_t using precisely

25(E K^2 + 2 S0 q n K + q^2 n^2) <= n^2 K^2.

For usable halves the largest q in [0,K/2] is found by integer bisection. Unusable halves have q=0 and no individual claim. A separate matrix computation recomputes E and S0 and checks the inequality at q and its failure at q+1 (unless q=K/2); no floating point is used.

All 524 pairs pass, six individual halves are unusable, and no pair has two unusable halves. Minimum certified radius is 10292/1000000=2573/250000, at row 110 (n=320, q_u=1473, q_v=3673). It strictly exceeds 5/487 since 2573*487=1253051>1250000. Maximum is 118580/1000000 at row 270. 519 radii are at least .02, 457 at least .05, 135 at least .10. The per-center values, rather than the modest uniform improvement, are the main potential benefit for the uncovered cells.

Inputs: ResidualPairs.lean blob 37fe5529810407acac306edff43554329c0faf57 at 8adf3d8d3e248f0f8735c3a587562540b4c07d31 and graph-audit.json blob ef3f1feb4972d4ad9a0465de1addb720d15e6273 at 5fea72e026cb2478884322aa310bc4f8d81a6fcd. Executed BigInt calculation and independent matrix endpoint comparisons in this run; exact script and JSON committed and read back, respectively blobs 24dcdb69297b7cac28f4d2b068d3658c0321c95f and dda0761a74d5029a40fbfbc0f4470223a3513fcd. Standalone replay: node verify-separate-deficits.mjs ResidualPairs.lean graph-audit.json > replay.json; cmp replay.json separate-deficits.json. The committed standalone script has not been run separately in Node yet.

## Native verification of the earlier generic transfer

Run 49063547534, job 150920504489, exact head 8adf3d8d3e248f0f8735c3a587562540b4c07d31, completed success. Hosted independent integer replay: 524 rows, zero mismatches. Actual fresh compiler axiom lines for all eleven targets were inspected; each lists exactly [propext, Classical.choice, Quot.sound]:

- W160DegreeTransfer.increment_of_degree
- W160DegreeTransfer.of_deficit_degree
- W160DegreeTransfer.reference_spread
- W160DegreeTransfer.pair_degree_radius
- W160DegreeTransfer.bottleneck_reference_radius
- W160DegreeTransfer.weighted_mantel
- W160DegreeTransfer.reference_spread_triangle_free
- W160DegreeTransfer.of_deficit_spread
- W160DegreeTransfer.sparse_pair_spread
- W160VegaSpread.triangle_free
- W160VegaSpread.sparse_mask_of_pair_spread

Artifact 16655186803, 979003 bytes, upload log SHA256 25ceae397a2345342079c4123d8940263b48fcd46a641dcbe50b9d1bfca18c68. ZIP not independently downloaded/extracted. This establishes acceptance of the previous generic declarations, not the new separate-deficit argument or 524-row numerical catalogue in Lean.

Next: independent owner review, kernel-formalize the separate threshold combination and catalogue, then use individual radii for whole-cell coverage. No changes to 991/1006 verified baseline, no upstream filing and no root credit.
