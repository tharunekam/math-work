# Real lower-band control

This verifier proves a weighted inclusion for every compatible physical row-group history. The first strict control is the first column of physical m5 input `04008c01df9fe7ef8`, with 17 rows, zero new holes and exactly 48 distinct emitted seams. Its unchanged 71-node table is a positive control; removing one reachable word is a negative control. The soundness theorem and both closed checks are submitted to the pinned Lean kernel. They are not yet claimed checked; the full-band geometric connection and complete finite exclusions remain open.

Source proposal: `1a417bfd5bb84b37758a327a399b1a9877b21d3c`.
