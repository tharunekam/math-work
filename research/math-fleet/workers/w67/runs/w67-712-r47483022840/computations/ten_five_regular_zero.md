# Regular ten-point parent census: uncovered-pair subcase

W67, w67-712-r47483022840, generation 1. Disjoint scheduled K5^3 work. This is a conditional finite obstruction, not the root.

Write T(n) for the minimum number of triples meeting every five-set. Use T(7)>=5, T(8)>=8, T(9)=12, and the previous native proof of T(10)=20 and T(11)=29.

## Reduction and scope

For a 20-triple cover on ten vertices, the maximum degree is 6, 7 or 8. Maximum 7 would give a thirteen-triple nine-point parent with a seven-pair link, previously excluded by the complete native normalized thirteen-parent census and the terminal check. Maximum 8 gives a twelve-triple nine-point core, necessarily STS(9), hence affine. The earlier affine eight-link enumeration found all 54 links in one orbit. The explicit previous ten-point witness has maximum degree 8, so the nonregular branch is covered by its four nine-pair first links and forty one-spoke terminal exclusions. The transport of these earlier native catalogues is not yet fully registered in Lean.

For the remaining six-regular case, suppose a pair has codegree zero. Delete its two endpoints, leaving 20-6-6=8 triples on eight vertices. All degrees are <=3 by T(7)>=5, and their sum is 24, so they are all three. Normalize one vertex's three-pair link into the five types (three separate edges; a two-edge path and separate edge; triangle; star; three-edge path). The census below generates every resulting cubic eight-point parent, extends it by six pairs (maximum degree 6), then extends it by six pairs with exact final old degrees 6. The first new vertex has degree 6 already and cannot appear in the second link. Therefore all possible six-regular ten-point covers with an uncovered pair occur among these normalized rows, up to relabeling.

Completeness of the search: choose an unmet four-cap and branch over every admissible pair in it. If all caps are hit, branch over every possible padding pair to the exact budget. The chosen pair set determines the residual rows, degree vector and budget, so memoization by that set is sound. Degree ceilings and the exact target degree pruning are necessary conditions; the maximum-hit pruning follows because a union of b pairs' covered rows has cardinality at most b times the maximum number of rows any available pair hits. All enumerated terminal covers are checked for regularity, coverage and absence of the marked pair. Colored incidence graph isomorphisms give precisely vertex relabelings (point and triple nodes cannot exchange colors).

There are 92 distinct normalized rows in four classes. Each representative admits no nine-pair extension, **even without any degree ceiling**: an independent bounded search on the residual cap set, without the degree state, returns false for each. Thus this entire subcase cannot be the ten-point core obtained by deleting a codegree-one high pair of a hypothetical 39-triple twelve-point cover.

The remaining ten-point core case for a light high pair is six-regular with every pair covered. The nine-high twelve-point pattern with no light pair also remains open. No claim of ex(12,3,5)=180 is made.

## Executed source and output

Source `computations/ten_five_regular_zero.py` at commit 1b0daf52344afca5a74fe3f5602236db5785ba08; Git blob cf94ffd57327c02e30b283344bb34ef0a9b867ac; SHA-256 1b72e3c3a3880b23b19198c586f1c8ff64d6f48305e96611d11c8ff689b981e7. Source read back from branch with matching blob. Command `python /tmp/w67_regular_zero.py`, exit 0. Actual stdout:

```
normalized cubic 8 (6, 24, 96) 8
normalized cubic 8 (6, 12, 48) 1
normalized cubic 8 (6, 12, 10) 1
normalized cubic 8 (6, 10, 18) 0
normalized cubic 8 (6, 12, 24) 0
14-triple parents 2592 nodes 46308
regular 20 with zero pair 92 nodes 23785
distinct labelled rows 92
isomorphism classes 4 sizes [36, 52, 2, 2]
class 0 parent [7, 13, 49, 52, 74, 138, 208, 224, 259, 261, 262, 265, 268, 304, 522, 592, 608, 656, 672, 704] first links 0 nodes 27015
class 0 one-spoke successes 0 terminal states 0
class 1 parent [7, 13, 49, 52, 74, 138, 208, 224, 259, 261, 262, 274, 328, 392, 529, 532, 552, 608, 672, 704] first links 0 nodes 31413
class 1 one-spoke successes 0 terminal states 0
class 2 parent [7, 13, 49, 52, 74, 138, 208, 224, 266, 304, 321, 324, 385, 388, 517, 530, 536, 546, 552, 704] first links 0 nodes 26113
class 2 one-spoke successes 0 terminal states 0
class 3 parent [7, 11, 13, 14, 112, 176, 208, 224, 259, 261, 262, 265, 266, 268, 560, 592, 608, 656, 672, 704] first links 0 nodes 12770
class 3 one-spoke successes 0 terminal states 0
unrestricted 0 False 37666
unrestricted 1 False 46857
unrestricted 2 False 41916
unrestricted 3 False 16860
```

Candidate `FleetHelpers/TenFiveRegularZero.lean`, commit 1d5234b5f5ae67616bd6dbfaa075d7dee390b144, blob 9dc49e4e884bd0c678dd43a8cb509e5d3e95c99b, states the four terminal obstructions and transfers the pruned search's completeness into a lower bound on link cardinality. The prerequisite FiveCoverSearchPrune is already queued in 47567540661 (as is the eleven-point witness in 47555823408); do not duplicate either build. This candidate is not kernel-verified and the normalized roster transport remains native. The exact limiting density for (4,3), for (5,3), and the general root remain open.
