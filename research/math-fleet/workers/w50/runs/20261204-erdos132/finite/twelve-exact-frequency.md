# Exact frequency counts on twelve sites

The twelve-site triangular-lattice example has squared distances 1, 3, 4, 7 and 9, with respective multiplicities 24, 15, 12, 12 and 3. Its three rare lengths are 2, √7 and 3. Removing the point with triangular coordinates (1,1) gives an eleven-site set with exactly two rare distances.

The independent replay in `checks/replay_six_length_profiles.py` traverses all extensions of the published ten-site cores with at most six lengths. It computes equality of squared lengths in the exact coefficient field. The replay includes 15 labelled twelve-site extensions with five lengths and 440 with six. All 455 have at least three rare lengths. There are eleven distinct sorted multiplicity vectors across these two cases. The data include a labelled representative for each vector and its generating core. The full geometric completeness of the core and extension lists is an external result.

For more than six distances on twelve sites there is a direct counting proof. If there were at most two rare distances, at least five of the at least seven lengths would each use thirteen or more pairs. At least two further pairs are needed to realize the other two lengths. This would require at least 67 of the 66 available pairs. More generally the same argument for 2m sites with D>m gives R≥D−m+2.

Together with the published completeness theorem, these calculations give exactly three as the minimum at twelve sites. The Lean modules `EvenRareExcess` and `LatticeRareExamples` target respectively the general counting theorem and the unconditional geometric examples. Neither module imports a classification theorem.

The underlying exact ten-site cores and growth algorithm come from [Alon Amit's planar-distance-sets repository](https://github.com/alonamit1729/planar-distance-sets/tree/2291ca086a40cbe91af37edcaaa608d5d0b4cab1/seven-distances/six). The complete enumeration of twelve-site configurations at this distance cutoff is in [The Largest Planar Seven-Distance Sets, section 7](https://github.com/alonamit1729/planar-distance-sets/blob/2291ca086a40cbe91af37edcaaa608d5d0b4cab1/seven-distances/paper/seven-distances.tex).
