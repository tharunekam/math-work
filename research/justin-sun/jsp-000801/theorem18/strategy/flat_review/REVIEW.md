# Independent ordered-flat and rank-four checks for Erdős 963

The check covers the flat enumeration used by the maximum-sum odd-basis proof and its separate rank-four case. It does not verify the choice of label menus or the section certificates on the retained flats. It is exact C++ and Python verification, without Lean.

## Independent flat enumeration

The implementation expands all 80 signed ternary vectors of support three. It subtracts vectors with different supports, primitive-normalizes and identifies opposite rows. Discarding the rows which themselves would contradict dissociation leaves 440 projective normals. Only 140 meet the strict positive ordering cone.

For deduplication, flat_review.cpp uses rational reduced row echelon form encoded as primitive integer rows, with positive pivots. Each new row is reduced against the existing echelon basis, its pivot is removed from all existing rows, and the rows are sorted by pivot. To form a basis for the rational kernel the code assigns one free coordinate at a time, clearing denominators by the least common multiple of all pivots.

The five strict inequalities for a parameter b are b_1>0 and b_i−b_{i−1}>0 for i=2,…,5. The checker substitutes the kernel parametrization and eliminates the free variables by homogeneous Fourier–Motzkin. Every positive coefficient in an eliminated coordinate must give a lower bound strictly below every upper bound from a negative coefficient. Their positive linear combinations supply exactly these constraints, whereas one-sided bounds impose no constraint on the remaining variables. A strict zero inequality is impossible. This test does not use the producer's extreme-ray computation.

The five basis elements can be dissociated at a relatively open point of the kernel exactly when there is no identically zero ternary relation there. The checker independently computes all subset sums of their vectors in free-coordinate space and compares them directly. If this test passes, the finitely many nontrivial equality hyperplanes cannot cover any nonempty open set of strictly ordered parameters.

The 140 retained rank-one rows produce 7,763 distinct rank-two flats, of which 4,195 meet the strict-order cone and 3,821 pass both conditions. Extending those 3,821 parents by each of the 140 rows gives 145,503 distinct rank-three flats before the strict-order test, 25,151 afterward, and 19,346 after the dissociation test. Every relevant rank-three space has a two-row generating subspace admitting the same strict-order and dissociation witness, so extension from those parents is sufficient.

The canonical flattened bases are written to rank1_rows.tsv, rank2_rows.tsv and rank3_rows.tsv. compare_flat_lists.py independently applies Fraction Gauss–Jordan elimination to the producer's published bases. It compares sets of normalized rows and checks the submitted list for duplicates. Both ranks had zero missing rows, zero extraneous rows and zero duplicates.

## Independent rank-four certificate

If four independent projective short rows annihilate a primitive integer basis D in five coordinates, their signed 4-by-4 maximal-minor vector is nonzero and spans the same kernel. It is an integer multiple of D, since the coordinates of D have gcd one. Each matrix row has squared Euclidean norm at most ten, and restricting it to four coordinates does not increase its norm. Hadamard's determinant bound therefore gives |D_i| ≤ (sqrt(10))^4 = 100. The largest admissible positive odd integer is 99.

rank4_review.cpp derives its entire short-row pool from signed-triple differences, then scans every increasing primitive positive odd five-tuple with maximum at most 99. The rank test is Gaussian elimination over the field of 101 elements. Every nonzero four-by-four minor has absolute value between one and 100 and survives modulo the prime 101, so rank at least four is recognized exactly. A bitset of subset sums tests dissociation.

For every retained D the checker enumerates all possible positive odd differences between two of its 32 subset sums. This is exactly the full possible signed odd span. It computes compatibility of exterior pairs by testing four basis members and both points with bitsets. The clique DFS intersects vertex neighborhoods and partitions the remaining vertices into independent colors only for an upper bound. When more than two exterior points are present it searches directly for any new dissociated six-set, adding a value to a partial subset only when its subset-sum bitset is disjoint from its translate. The recursion requires five companions in addition to the newest value. Since even the sum of six possible exterior values is at most 6·5·99 = 2970, the 3072-bit subset-sum representation is exact.

All admissible rank-four bases are subjected to the complete extension search. No earlier interval bound or prior positive-set search is needed for this check. The separate program veryshort.cpp used ordinary integer rank elimination and mixed the earlier small-basis coverage with a signed-span DFS; it gives an additional comparison of the count of retained bases.

## Reproduction

Compile flat_review.cpp and rank4_review.cpp separately using g++ -O3 -march=native -std=c++20. Run the flat checker with its output directory as the only argument, then run python compare_flat_lists.py PATH_TO_PRODUCER_FLAT_JSON_DIRECTORY. Run the rank-four checker without arguments. Completion receipts are in run.log, comparison.log and rank4.log.
