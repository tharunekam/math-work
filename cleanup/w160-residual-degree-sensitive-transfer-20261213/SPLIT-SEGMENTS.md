# W160: segment subdivision by two convex deficit certificates

Continuation of PR #813, using original W160 graph, reference pairs and rounding contributions (see README.md). No whole-cell or registered-root claim.

## Two-region theorem

Let C be a usable single-half deficit function or a paired sum deficit function, with threshold q as in CONVEX-REGIONS.md. Set s_j=q-C(w_j), s_k=q-C(w_k). By convexity C((1-lambda)w_j+lambda w_k)<= (1-lambda)C(w_j)+lambda C(w_k). When s_j>=0 and s_k<0 the certificate guarantees all parameters 0<=lambda<=s_j/(s_j-s_k). If both margins are nonnegative it guarantees the whole segment. If another certificate starting at w_k guarantees length beta, and the first guarantees length alpha with alpha+beta>=1, the whole segment is certified. The two certificates can be different halves, including different reference pairs, because each independently supplies sparse-half existence on its own closed subsegment. This does not infer coverage merely from different endpoint certificates. No common half across the entire segment is needed.

Compute the maximal guaranteed chord reach in each orientation, over all certificates active at the starting vertex. For reference denominator n and endpoint denominator m, the signed integer margin is q_units*n*m - 10^6*deficit_numerator. For endpoints j,k multiply each margin by the opposite endpoint denominator before computing the reach; the common denominator then cancels. Compare all fractions by exact cross multiplication. Independently check the chosen joining point by recomputing both positive-part loss sums directly from its rational capacity vector, not from the chord. Convexity plus these actual endpoint/join certificates suffices. This is a sufficient, not exhaustive, segment-cover test; interior-only regions and tighter piecewise-linear reaches are not counted.

## Reproducible calculation

Inputs: original ResidualPairs.lean blob 37fe5529810407acac306edff43554329c0faf57 and separate-deficits.json blob dda0761a74d5029a40fbfbc0f4470223a3513fcd. Executed the census function in JS against exact fetched bytes. The committed standalone script (f43c18dad77fc34e93a4663fb26308f344d7ac12, blob fea123f61f440b116ab976d7d8268a94083919a4) has not yet been executed as a separate Node process.

- 524 distinct centers, 1566 usable single or paired certificates
- 137026 unordered segments
- 2347 covered by one certificate (reproduces prior census)
- 1100 additional covered by two endpoint-anchored certificates, each joining point independently re-evaluated with exact integer positive parts
- 3447 total covered; 133579 not certified by this test

Run: node verify-split-segments.mjs ResidualPairs.lean separate-deficits.json witnesses.json
The optional output contains one exact rational joining point and two reference/type IDs for each new segment (types 0=left, 1=right, 2=sum).

## Native receipt for preceding six declarations

Run 49072710648, job 150949734655, head 57be32da4851f04d2bf34828974df77a2618bc25, success. Hosted Node replay and cmp of all 524 separate thresholds and convex-region census passed. Actual compiler output ThresholdRegions 0. Each of the following fresh printed axiom reports lists exactly [propext, Classical.choice, Quot.sound]:

- W160DegreeTransfer.deficit_nonneg
- W160DegreeTransfer.deficit_convex
- W160DegreeTransfer.sparse_of_threshold
- W160DegreeTransfer.select_threshold
- W160DegreeTransfer.sparse_of_two_thresholds
- W160DegreeTransfer.deficit_sum_segment

Artifact 16658643782, 1131382 bytes; metadata and upload log agree on SHA256 bcbdcf4587a19abbcbd80cc0227ce8745cbe3744c731084996a065ca89528ebe. ZIP not independently extracted. This receipt does not certify the new two-region numerical census in Lean.

Owner review and integration remain required. Whole-cell count remains 991/1006; no root or upstream submission claim.
