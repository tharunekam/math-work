# Four planar sites contain a nonacute triangle

FourPointNonacute.lean proves that four indexed planar sites contain three distinct indices satisfying the squared-distance inequality for a nonacute angle. Repeated sites are covered.

The proof works with the determinant of twice the Gram matrix based at the first site. Assume all twelve vertex-angle inequalities are strict. Name its diagonal entries a,b,c and its off-diagonal entries d,e,f. Permute the three vectors so that d is the smallest off-diagonal entry. The angle inequalities give positivity of a-e, b-f, and c-e-f+d. The remaining coefficients d, e-d, and f-d are nonnegative.

The determinant expands into sixteen nonnegative cubic monomials, including the strictly positive product (a-e)(b-f)(c-e-f+d). The source groups these into eight terms. The existing PlanarGram.gram_eq_zero theorem gives a contradiction.

This is an angle-free prerequisite for the planar squared-distance-sum bound. Given a diameter bound D, the nonacute vertex has the sum of its two selected squared spokes at most D². Its third spoke is also bounded by D². Consequently some vertex of every four-site set has squared-spoke sum at most2D².

Selecting a triple with largest internal squared-distance sum makes every outside point's sum to that triple at most2D² by the four-site bound and the three replacement inequalities. Removing the triple yields the recurrence S(n+3)≤S(n)+(2n+3)D². For nineteen sites this gives S≤120D². The finite-sum and maximal-triple assembly remain to be written.

The source has one exported theorem and no proof holes or custom axioms. Native compilation and axiom auditing remain pending.
