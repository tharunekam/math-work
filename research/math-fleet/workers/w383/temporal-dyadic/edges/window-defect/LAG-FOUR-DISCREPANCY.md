# Discrepancy on an arbitrary interval

For the enlarged singleton boundary, let B(t)=L(t) XOR R(t+s) XOR I(t) with any inside sequence I and any relative translation s. On a length-N interval J,

    |2·number of positive B in J − N| ≤ 4 + number of t in J for which I(t) differs from I(t+4).

Where the interior agrees four phases apart, the two outputs are complementary. Where it differs, the two outputs can add an excess or deficit of one away from a balanced pair. Summing the two translated counts leaves at most four endpoint positions. This gives exact quantitative stability of the half-frequency obstruction. It does not estimate the changes of the physical strict interior.

The candidate strict Lean declaration is `Rule30BoundaryObstruction.discrepancy`.
