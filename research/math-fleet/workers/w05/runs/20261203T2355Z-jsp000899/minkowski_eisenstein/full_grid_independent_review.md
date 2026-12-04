# Independent review of the 36-site double-hexagon exclusion

Reviewer: parent research agent, independent of the author of the search. Reviewed the mathematical reduction, Python stratum generator, inherited exact line intersection and coordinate routines, C++ subset search, recorded outputs and controls. This review does not claim a Lean proof or a solution of the unrestricted prize target.

Bound source files:

- `full_grid_strata.py`: SHA256 `4b07a2767d7ec251143130b5d5ccfcc08632458a370c10362b8c253544fd8e15`.
- `full_grid_check.cpp`: SHA256 `3fa9fba565265918a3059e13da5231582c0d4593bac94139bba8b1f373337a8e`.
- Result `full_grid_check.txt`: SHA256 `42873a6b9a68e6124fccbcd6236bbe4c3af0cff069ee09a7c338839f9f948762`.

I independently recomputed the 60 global length profiles and 29 anchor profiles. The 35 anchor neighbors split into six double profiles and 23 singles. Thus a hypothetical n=2s+2 subset, s≥7, forces an anchor collision. Independent relabeling of the two regular factors legitimately puts a selected label at (0,0), allowing a changed arbitrary parameter t. The full parameter enumeration remains valid under this reindexing.

Rank-one cases use equality of restrictions to the entire collision plane. Extra special collinearities only make the relaxed search harder to satisfy. Every further length collision yields an independent second equation included by the generator. Its exact rational affine-line intersection with the norm paraboloid covers rational points and the two irrational quadratic roots. For the latter, equal values of rational affine functions occur precisely when they agree on both basis vectors. The same fact justifies each determinant test. Duplicate-site parameters are separately enumerated, and retaining the least label of each zero-distance class does not remove a distinct physical site or the anchor.

I checked each pruning invariant. A site lacking n−1 neighbors in its s largest color classes cannot participate in a solution. Iterating this removal is safe. Palette additions beyond budget are impossible. The cross-edge bound is an upper bound because it counts all available candidates and takes the most frequent possible new colors, ignoring restrictive compatibility. The recursive ordering covers every anchored subset once, and its determinant masks reject a triple precisely when the most recently added two members become available. It never assumes that arbitrary point sets are symmetric.

There are at most 60 color bits and 36 site bits. The line and rational bases are derived from normals whose coefficients are bounded by the small integer distance profiles; a direct conservative bound on Plücker minors, quadratic coefficients, rational roots, and their evaluations remains many orders of magnitude below signed 64-bit capacity. The recorded undefined-behavior-sanitized replay additionally returned exit 0 with byte-identical output. Positive and negative abstract controls test successful search, duplicate-label collapsing and triple rejection; these controls are explicitly not Euclidean examples.

I found no gap in the stated restricted exclusion. The recorded run has 97,936 strata, 4,448 surviving fixed-size search cases, 454,860 search nodes and zero candidate subsets. I did not independently replay the full C++ run; the source/invariant review and the author's exact execution receipts are distinguished here. The independently replayed earlier C3-mask search is a separate receipt.
