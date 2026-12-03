# Independent root review: paired square and grid certificates

Reviewed 2026-12-03 09:36 UTC. This covers the finite construction in
parametric-certificate/finite-17-39.md, extended to n=7,...,39. It is not a
Lean or official-checker receipt.

For exponents (1,3), replacing the pair with probabilities (stay,inward,outward)
=(6,1,1)/8 changes its expected monomial by exactly (a_j^2/8)(a_i-a_j)^2.
Unchanged coordinates give a nonnegative monomial multiplier. Different pairs
are disjoint, so increments telescope. Uniform matching or final permutation
averaging preserves exchangeability and validates histogram computations.

For equal-length and equal-total integer vectors, the lower convex puts
H_j=sum_i max(j-c_i,0) characterize majorization. A target bounded by4 needs
only j=1,2,3: at j>=4 its put equals nj-r, a lower bound for any donor. At
j<=0 both are zero. The translation H_3-(n+2) equals sum_i max(c_i-3,0)
since r=2n-2. Thus the verifier's three coordinates suffice exactly.

Rounding each supply coordinate downward to a demand level cannot create an
invalid majorization match. Every grid edge decreases one coordinate. Exact
vertex balances with positive integer edges give a finite acyclic flow, which
decomposes into a supply-to-demand coupling without reusing any mass.

Unit balancing of donor entries U>=V+2 has paired polynomial difference
(xy)^V (x-y)^2 times the sum of x^j y^(U-V-2-j), j=0,...,U-V-2.
Symmetrizing and telescoping gives the monomial-mean comparison. Every squared
coordinate difference has nonnegative coefficients after ordered cumulative
substitution, as do all monomial multipliers. This proves H2 from the flow.

The ordered chain a_i=x_i^n has nonnegative adjacent differences by factoring
the difference of powers. Muirhead rounds the balanced exponent vector
(b,...,b) using b entries n and n-b entries0. The original full and empty
pure-factor subsets coincide; the verifier correctly doubles the empty weight.

The independent verifier reconstructs the multinomial distribution using box
counts z,o,t,h, first-heavy-box occupancy recurrence, box factor n!/(z!o!t!h!),
and ball factor r!/(N!2^t), dividing by n^r. It independently reconstructs the
rounded hypergeometric law and convolves pair weights6,1,1. Both masses are
checked to sum to1. Witness denominators clear all masses exactly. Every edge
is checked for positive integer weight, valid adjacent coordinates and unique
identity. Every final vertex balance must be zero.

Root execution: python3 mo121687/parametric-certificate/verify_7_39.py, exit0:

    Validated all 33 dimensions 7 through 39 and 74295 positive integer edges.

Root also reran uniform/verify_low_dimensions.py, exit0: original n3 has91
coefficients; H2 n4,n5,n6 has84,495,3003 coefficients. All minima are0, with
respectively3,4,5,6 zero coefficients. These computations cover all n<40.

Verdict: the finite mathematical argument and exact stored witnesses pass
review. Lean soundness and arithmetic reflection remain required for official
acceptance of the registered root theorem.
