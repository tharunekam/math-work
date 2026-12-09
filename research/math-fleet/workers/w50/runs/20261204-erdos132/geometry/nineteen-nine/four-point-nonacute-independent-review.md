# Independent review of the four-point nonacute and squared-spoke lemmas

The reviewed three-export source is FourPointNonacute.lean at bda96c03e38dbada863d1754ed90578df88d9060. Its imported finite/PlanarGram.lean was read at the same commit. The initial determinant proof was also reviewed at cfae7bda39c136bc793ea91524ca7ccc15ebe6b3. The squared-distance convention gives precisely the determinant of twice the three-vector Gram matrix used by the proof.

The independent checker expands both sides of the determinant identity over the integers. The residual polynomial is zero. In the six nonnegative variables of the decomposition, the expanded right side has sixteen positive-coefficient monomials, including the product of the three strictly positive diagonal remainders.

The minimum-off-diagonal cases use the identity permutation, the permutation of vectors to positions two, three, one when f is minimal, and the interchange of the last two vectors when e is minimal. Each acute-angle inequality becomes the required positive diagonal remainder. The twelve strict triangle inequalities force positive determinant, contradicting the planar Gram identity.

All 20475 multisets of four sites from the five-by-five integer grid were checked, including 12650 sets of four distinct sites. Each has a nonacute triangle and a vertex whose three squared spokes sum to at most twice the largest squared distance. A triple maximizing its internal squared-distance sum also leaves its fourth site with squared-spoke sum at most that bound. There were zero failures in all three checks.

The four-point spoke theorem partitions the four indices into the nonacute triple and its one-element complement. The selected two spokes sum to at most the squared-diameter bound, and the remaining spoke has the same bound. The maximal-triple theorem then treats each possible small-spoke vertex. If it lies in the chosen triple, the corresponding replacement inequality bounds the outside spoke sum by that vertex’s spoke sum. The supplied statements cover repeated sites and arbitrary common squared-diameter bounds.

The executable check ran in V8 using integer arithmetic. Native Lean compilation remains pending and is tracked separately. The JSON receipt retains the exact source digests and names all three exports.
