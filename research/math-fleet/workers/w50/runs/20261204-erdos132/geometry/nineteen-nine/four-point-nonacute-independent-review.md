# Independent review of the four-point nonacute lemma

The reviewed source is FourPointNonacute.lean at cfae7bda39c136bc793ea91524ca7ccc15ebe6b3. Its imported finite/PlanarGram.lean was read at the same commit. The squared-distance convention gives precisely the determinant of twice the three-vector Gram matrix used by the new proof.

The independent checker expands both sides of the proposed determinant identity over the integers. The residual polynomial is zero. In the six nonnegative variables used by the decomposition, the expanded right side has sixteen positive-coefficient monomials, including the product of the three strictly positive diagonal remainders.

The minimum-off-diagonal cases use the identity permutation, the permutation of vectors to positions two, three, one when f is minimal, and the interchange of the last two vectors when e is minimal. Each supplied acute-angle inequality becomes the required positive diagonal remainder. The twelve strict triangle inequalities therefore force positive determinant, contradicting the planar Gram identity.

All 20475 multisets of four sites from the five-by-five integer grid were checked, including 12650 sets of four distinct sites. Each has a nonacute triangle and a vertex whose three squared spokes sum to at most twice the largest squared distance. A triple maximizing its internal squared-distance sum also leaves its fourth site with squared-spoke sum at most that bound. There were zero failures in all three checks.

For the maximal-triple step, if the small-spoke vertex is one of the chosen triple, replacing it by the outside site bounds the outside spoke sum by that vertex’s spoke sum. This verifies the stated recurrence strategy. The finite-sum assembly belongs to the parent lane.

The executable check ran in V8 using integer arithmetic. Native Lean compilation remains pending and is tracked separately. The JSON receipt retains the exact reviewed source digests.
