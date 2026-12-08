# Attainment of every generated score

`PhysicalScorePages.cap23_upper` bounds each selection supported on a width-23 mask. The complementary theorem `PhysicalExactness.cap23_attained` constructs a progression-free selection with exactly that score. The upper-bound oracle used in the H1 and H2 candidates remains independently usable.

The new proof inverts the physical population/AP truth table and each single-coordinate superset expansion. When the last coordinate added to a support was absent in the original selection, deletion of its set bit gives a witness at the preceding expansion. Following the successful rank-plane test and decoding the four-digit score bank gives an attaining selection.

The numeric cross-check in `maximizers.mjs` performs an independent maximum-and-count subset transform across all 8,388,608 physical words. Its support intersections match every strict one-site capacity deletion, and its per-rank counts are recorded in `maximizers.json`. The Lean attainment theorem is a proof candidate pending a stock kernel receipt.
