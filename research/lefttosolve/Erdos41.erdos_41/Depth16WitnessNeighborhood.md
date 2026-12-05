# A finite neighborhood exclusion at depth sixteen

Normalize the first entry of a row to zero. Each of the seven rows in the receipt is a verified integer B₃ row. Every normalized sixteen-point B₃ row whose cubic price is strictly below 2482/3375 has at most eleven elements in common with each of those seven rows.

The search takes each distinct twelve-point subset containing zero from the seven rows. It adds the four missing integers in ascending order, interleaving them in every possible position relative to the twelve fixed integers. At a partial row with m missing entries, an existing ith entry can finally have rank at most i+m. The strict deadline at that rank bounds necessary fit. All insertions lie below the strict rank-sixteen cap. In particular every strictly improved row sharing twelve points is reached from at least one of the seeds unless a true triple collision rules it out.

For each trial x the first mask tests whether x+a+b is an existing triple sum. Scalar checks likewise reject an existing triple sum of the form 2x+a or 3x. Each exclusion records two genuinely different unordered triples since x is new. The resulting recurrence exhausted 5,265 seeds. It visited 5,265, 170,468, 495,800, 22,849, 0 rows after adding respectively zero through four points.

Run `python verify_depth16_neighborhood.py` from this directory to reproduce the receipt. This calculation only restricts improvements that share a specified seed. The unrestricted interval remains 1739/2744 ≤ d₁₆ ≤ 2482/3375. Neither endpoint of this interval is asserted sharp.
