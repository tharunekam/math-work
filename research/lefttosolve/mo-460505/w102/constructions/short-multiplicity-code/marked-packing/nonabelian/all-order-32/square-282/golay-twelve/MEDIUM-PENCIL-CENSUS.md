# Complete two-medium pencil census and original-coordinate exclusions

The two-medium section has **35,512,128** labeled pairs of medium pencils, with the direction of B fixed and its three maximum–B pairs as yet unordered. Applying the 39 ambient hyperplane cuts removes **1,503,360** of those arrangements when B has the direction of a projected light, and **1,272,672** when B lies on the missing projective line. The counts of possible four-point hole sets fall from 1,592 to **1,560 and 1,568**, respectively. Of the three labeled Golay sections, B=41 falls in the first case and B=136,459 in the second.

## Enumerating every pair of medium pencils

For the four holes and their determined common A–B pair, enumerate the seven-line covers at A, the three additional B pairs and all five-triple covers at B. The two medium pencils have at most one common exterior point per pair of distinct blocks. The three new pair midpoints are collinear modulo the direction of B as proved in FIVE-PENCIL-LIFTS.md.

| Hole orbit | Labeled hole sets | Arrangements per hole set |
| ---: | ---: | ---: |
| 0 | 24 | 12,960 |
| 1 | 48 | 19,440 |
| 5 | 432 | 28,280 |
| 6 | 8 | 12,960 |
| 9 | 432 | 28,280 |
| 12 | 216 | 8,928 |
| 13 | 432 | 18,060 |

The other nine orbits contribute zero. There are 128,908 arrangements over the seven representatives. Restoring their multiplicities gives 35,512,128. One program carries all A covers through the B search using bitsets. The independent Python computation fixes A first and memoizes the number of ways to complete B on each residual point set. They agree separately on all sixteen orbits.

## Tests on the 39 ambient hyperplanes

Let a cut of the 23-point projection have m exterior points. Exactly j=0 or j=3 of the nine projected light directions are parallel to it. The former alternative occurs at the unique missing light line at infinity. Subtract from the exact (W−24)/3 host count the internal quadrangle and every wholly contained additional host already specified by the two medium pencils. Call the difference d.

At each maximum, its ten unknown slots consist of nine light pairs and one affine triple. Let u count the cut points left after removing its own B pair. Without a contained block, the 9−j transverse light pairs and the triple can cover at most 10−j cut points. A wholly contained pair or triple increases that bound by at most two. Thus distinct additional hosts through this maximum number at least max(0,ceil((u−10+j)/2)). Sum over the three maxima to get a lower bound on d.

On a cut missing the pivot, d also has an upper bound. If j=3, a single maximum adds at most min(4,floor(u/2)) contained hosts. If j=0, match the maxima to distinct whole triple lines, respecting their B pair and all exterior pairs already occupied. Other hosts counted by d are external-only parallelograms. As shown in EXTERIOR-PARALLELOGRAMS.md, one, two or three can occur on a cut. Their exact local upper bound follows by testing all affine four-point caps avoiding occupied pairs, then pairs and triples of these caps with disjoint pair sets.

The two implementations agree at all seven representative hole orbits and thirteen possible missing light lines. The orbit calculation restores the labeled count by averaging over the four lines containing the direction of B or the nine avoiding it. Whenever the holes contain a whole B-parallel affine line (orbits 0 and 6), the only permitted missing light line is the one at infinity of the affine plane spanned by the holes. Hence all 32 such hole sets are excluded when B has a light direction, and 24 of 32 when B lies on the missing light line.

## Arbitrary maximum pencils above 21 specified medium arrangements

Take the seven medium-pencil arrangements in medium-seeds.json transported to the three actual sections. In each of the 126 labeled cases, after trying every permutation of the three B pairs, enumerate all individual maximum pencils consistent with the fixed medium geometry and its linear lift equations. Every individual domain is nonempty. Combine two whole pencils only when their exterior blocks meet in at most one point and pairs with a shared light have disjoint endpoints. Solve the combined equations and test every remaining maximum pencil.

| Stage | Count |
| --- | ---: |
| Pairs from the two smallest individual domains | 180,146,774 |
| Geometrically compatible pairs | 34,483,127 |
| Linearly consistent pairs | 22,652 |
| Third pencils considered | 53,261,074 |
| Geometrically compatible triples | 1,435,914 |
| Linearly consistent triples | **0** |

The independent verifier derives the sign equations from literal Golay coordinates, eliminates the shared equations using dense Gaussian elimination, enumerates maximal pencils by their least uncovered point and uses ordinary ternary row arithmetic. The primary search orders the remaining block-label domains by size and reduces packed signed rows in the original 69 variables. Every individual stage count agrees for all 126 inputs. These 21 complete two-medium arrangements therefore have no original-coordinate lift with any choice of the maximal pencils. The other arrangements and the full weight histogram remain open.

## Reproduction

Use a C++20 compiler and Python 3 with NumPy. Feed medium-hole-classes.txt to count-medium-boards.cpp and export-medium-boards.cpp. Feed the board stream to screen-medium-planes.cpp, and pass its path to verify_medium_slices.py. verify_medium_counts.py performs the separate fixed-A count on the orbit representatives. The full signed search takes medium-seeds.txt on standard input. Run join-lifted-pencils.cpp with arguments 0, 21 and each permutation index 0 through 5. Pipe the output of export_lift_boards.py into verify_lift_join.cpp for the independent enumeration. All 126 exact counts are retained in five-pencil-complete-search.json.

Of the 21 specified arrangements, nine also fail the separate 39-cut test. The other twelve pass it and are excluded by the full original-coordinate calculation. compare_seeds.py identifies all 21 and supplies the violated cuts.
