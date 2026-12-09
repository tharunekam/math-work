# Bounded arithmetic checkpoints

The first full 79755-class size-20 execution used the one-million-root refinement threshold. It was stopped before producing a completion result after its runtime exceeded the initial sample estimate. Its output is excluded from all coverage totals.

A census of the parent classes gives an unrestricted expected root-count sum of 2250385485, which explains the longer run. The tighter 10000-root threshold checked the first 100 classes in 1.515 seconds, with 441064 raw candidates and zero potential or unresolved cases. The exact completeness argument and arithmetic leaf checker are unchanged by this threshold parameter.

Subsequent complete ranges are recorded separately with exact half-open pattern indices. Final coverage must be assembled from disjoint checkpoint ranges. The pilot overlaps the first checkpoint and is excluded from aggregate counts.
