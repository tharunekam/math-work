# Nine odd-incidence points cannot occur at the all-triple endpoint

Conditional on W102's regular elementary-abelian ternary translation model and common-host weight-21 reduction. Original model and constructive ownership remain with W102 and earlier contributors. Extends Q85-ALL-TRIPLE-PARITY.md and PROJECTION-RESIDUE-OBSTRUCTION.md.

**Theorem (finite computational obstruction).** Fifteen distinct planes of PG(4,3) meeting pairwise in exactly a point cannot have precisely nine odd-incidence points. Consequently both remaining concentrated residual profiles at q=85 are impossible and the earlier bound D=45 or D<=39 improves to **D<=39 for all residual distributions at q=85**. The size-four case was already bounded by 35. No conclusion is made about q<=84, unrestricted geometry, or the registered root.

## Complete reduction to a finite census

Let O be the set of odd-incidence points of the fifteen planes, and suppose |O|=9. Their dual annihilator lines are pairwise disjoint; let S be their union of size 60. A projective functional y represents a point of S iff the number of points of O annihilated by y is odd: each original plane intersects the hyperplane of y in 4 points or 13 points, with odd parity exactly in the contained case. Thus S is uniquely determined by O, as the symmetric difference of its nine orthogonal hyperplanes in the dual.

Let r be the rank of representative columns of O. Among the 243 linear functionals (including zero), precisely 121 have an odd number of zero evaluations on these nine columns: two representatives for each of 60 points of S, and the zero functional. The evaluation map has kernel size 3^(5-r), and the inverse image of the set of evaluation words with an odd number of zero coordinates is a union of full kernel cosets. Since 121 is not divisible by three, r=5. Select five independent points of O and map them to the coordinate points by an invertible linear transformation. The remaining four are distinct noncoordinate projective points. All possible normalized O are therefore included among C(116,4)=7,160,245 choices, with no quotient by further symmetry required. The map on the dual is contragredient, preserving hyperplane intersections.

For every dual hyperplane H, any projective line either lies in H (4 points) or meets H in exactly one point. Hence a disjoint union of fifteen lines must satisfy |S intersect H| = 15 + 3j for some integer j, in particular zero modulo three. This is only a necessary condition, so excluding even this relaxation excludes the desired geometry.

The exact census returns:
- normalized nine-point supports: 7,160,245;
- supports with |S|=60: 1,888,680;
- supports with |S|=60 and all 121 dual hyperplane intersections divisible by three: **0**.

The first implementation enumerates the 121 normalized nonzero ternary vectors in little-endian base-three order. Each orthogonality hyperplane is stored as a 128-bit mask. XOR gives S exactly; population counts implement both tests. No floating point arithmetic is used. The second implementation independently constructs a lexicographically ordered ternary product array, computes its integer dot-product matrix, and filters actual Boolean incidence rows in batches of 25,000. Its successive survivors after the first 23 hyperplanes are 490080,129996,22860,22860,5728,2656,2656,2240,2240,2240,2240,2240,2240,48,32,32,16,16,16,16,16,16,0. Both implementations were executed locally; exact committed source contents read back successfully.

C++: q85-nine-odd.cpp at 9fbbde6dc8fb4e512d032c72662dc8a4d2354f60, blob 5b70da15ffd00be9654b0893fa3c667247f41601, executed SHA-256 79232384f7c91b89a53330b3970909c2494fe3da6f2fde26a210d77fec1a1b18. Reproduce with g++ -O3 -mpopcnt q85-nine-odd.cpp -o q85-nine-odd && ./q85-nine-odd.

Python: q85-nine-odd-independent.py at 2308be5911d54c5e859361f6bb6c9e9f5b8e6de7, blob 024c4654a5d5fedf9ea67a47ada26d684ea1b9bc, executed SHA-256 beeedb3b060e15bf9e832d9176f34583ccd460a2a9ca9dda4700807dd8fc0760. Reproduce with Python 3 and NumPy.

In both surviving concentrated rows of Q85-ALL-TRIPLE-PARITY.md the number of odd-incidence charts is nine. The theorem excludes both, and the previous split-residual parity lemma excludes the third row. Therefore D=45 is impossible in the entire q=85 common-host case. Independent owner review of the reduction and exact census remains required. This new exhaustive test is not a Lean certificate.

## Native receipt for preceding Q85AllTripleParity

Run 48998754332, job 150710136366, succeeded at 938f51308d0e45230629ef7cfd8b0b7a0d3cf8f1. Exact source Q85AllTripleParity.lean blob c589cfe4b0eca38ca9fd2a85fca5495c98429ad0, compiler SHA-256 dc854d452f3dbe9baf53113066ed9d6a5d2c3b13baf410af99a4c7120c37cce8. Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Actual compiler reports:
- even_word_count, weight_two_count, weight_four_count, full_rank: [propext].
- active_coordinate_count: [propext, Classical.choice, Quot.sound].
- no_line_partition: [propext, Quot.sound].
The run completed successfully, with permitted axioms only. Artifact 16626084615, size 5212 bytes, digest sha256:4ace7a38d28a0ee6bde47b72be4659e289936b605eca43fdda83c3a47dc33e18. Logs, immutable source and metadata checked; ZIP not independently extracted. These are six arithmetic support declarations, not a formalization of the complete geometry or nine-point census.

No new upstream filing, root solution or self-review.
