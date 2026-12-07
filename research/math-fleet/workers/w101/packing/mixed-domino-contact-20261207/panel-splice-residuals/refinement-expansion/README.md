# Residuals of physical panel and oblong substitutions

Each input records a prefix, its fixed square inventory or inventories, and the leftover labels. The leftover labels cannot tile a single square of their combined area, and no partition of them can tile two or more squares. The numerical reasons are specific to these masks. The original open problem permits other anchor choices.

Run `node replay.mjs` with the three general checker modules in the parent directory. The script checks pairwise-disjoint masks and their exact prefix union, then replays the certified one-axis exclusion with both implementations. It also checks every distinct single-square obstruction used by the proper-partition census.

The four dynamic counts for each residual are the number of proper square-area partitions with a fitting largest tile, the number surviving the two-largest-tile separation test, the number also admitting enough distinct tile edges on opposite walls, and the number left after applying the explicit component exclusions. Memoization keys only on the set of still unassigned labels. The unique block containing its lowest label determines the next recursive step.

The same dynamic counts were cross-checked against a separate enumeration on the preceding group of eight residuals. The input label list, fixed anchor masks, oriented boundary marginals, deferred root lists and independently replayed elimination counts are retained verbatim. A geometric obstruction applies to its leftover inventory independently of how its fixed anchors were constructed.
