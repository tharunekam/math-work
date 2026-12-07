# An explicit boundary neighborhood for both twelve-site Vega graphs

Let G be the graph induced by original Vega16 mask 22526 or 24542. Give its twelve physical vertices nonnegative real capacities summing to one, and write m(w) for the minimum unordered edge energy of a selector of mass one half within the capacities. Set

$$
\eta=2^{-2^{2062}}.
$$

**If any individual vertex has weight at most η, then m(w)≤1/50. Equality holds precisely when the occupied physical graph is a complete blow-up of a five-cycle and each of its five cyclic classes has weight 1/5.** This holds on the full simplex, independently of which independent set is largest or which price region contains the weighting. The cutoff is deliberately conservative.

## The boundary and the exceptional set

Let E be the set of normalized weights satisfying both of the following conditions. Every physical half has energy at least 1/50. For every choice of five disjoint nonempty classes fully joined in cyclic order in the actual graph, at least one class has weight at most 1/6.

The minimum physical energy is continuous. To transport an old half to new capacities, clip each coordinate to its new upper bound and fill the lost mass from the unused capacities. If d is the mass removed, the two halves differ in L1 by at most 2d; d tends to zero with the capacity change. Comparing in both directions proves continuity since the edge energy is continuous on the compact cube. Thus E is compact.

Every zero-coordinate weighting is sparse by the 24 authenticated eleven-site homomorphisms and the equality theorems for Vega13 and Andrásfai graphs. If such a weighting belonged to E its minimum would equal 1/50, requiring five physically complete cyclic classes each of mass 1/5. Those classes contradict the second condition defining E. Hence E is disjoint from every coordinate face. Outside E, the first condition's failure gives strict sparsity. If the second fails, all five class weights exceed 1/6; by the thick-pentagon-core theorem, this gives the inequality and the stated equality criterion since 1/6>19/115. A complete balanced five-cycle blow-up attains 1/50 by the quotient calculation. [Deletion maps and equality statements](https://github.com/tharunekam/math-work/commit/49ef5bba309c8787d8b4f46188bda5060ab80502) · [Original thick-core inequality and equality](https://github.com/tharunekam/math-work/commit/ab193554dc168e53c14ac59281f02310ee8cff73)

## Integer formulas in eleven variables

Fix the tested physical site u and put t=wᵤ. Eliminate one different coordinate wₖ by normalization: wₖ=1−t−∑₁¹⁰xᵢ. The exceptional set now has a finite Boolean description in t and ten further variables.

If a half has two coordinates strictly between their lower and upper bounds, exchange mass between them. Its unordered energy on the feasible exchange interval is a concave or affine quadratic because the coefficient of the squared exchange is minus the edge indicator. An interval endpoint has no larger energy and removes one interior coordinate. Therefore the minimum is attained by an endpoint with all but at most one site either full or empty. For each of the twelve possible pivots j and each full subset T of the other sites, its pivot mass is 1/2−w(T). Impose the implication from its two linear feasibility tests to the integer quadratic inequality 100E−2≥0. There are 12·2¹¹ such endpoint templates. For all thick-class tests it suffices to use the same 4,096 atoms 6w(S)−1, one for every possible class subset; reuse them in the finite Boolean formula. Nonnegativity is linear.

All input polynomials have total degree ≤2. Their coefficient norm is the sum of absolute values of their integer coefficients. Before eliminating wₖ, the norm of 100E−2 is bounded by 100(66+11(11+1/2))+2. Substitution increases any degree-two coefficient norm by a factor at most 12². Thus every resulting atom has norm <2²². The independent verifier reconstructs the original 24 edges in each graph and exhausts every dependent-coordinate choice and every full-subset/pivot template, 589,824 substituted templates altogether. The actual maximum quadratic norm is **13,802** on each graph. Linear feasibility, normalization and class atoms are smaller.

## A projection-height bound using pairs

Consider any finite family of integer polynomials, each of degree ≤D and coefficient norm ≤H, in a last variable y and some base variables. Form a finite projection family as follows. Keep every coefficient as a polynomial in y. For every two members f and g, take the Sylvester matrix of every pair of their truncations in y to degrees d and e, with 1≤d,e≤D. Keep every square minor. For each single member f also take a degree-d truncation and its derivative, using the corresponding Sylvester matrix of degrees d and d−1 and all its square minors. Zero projection polynomials can be omitted.

Over a connected base cell on which the projection polynomials have constant signs, each specialized polynomial has constant degree or is identically zero. For every nonconstant f, the rank of the Sylvester matrix at its actual degree is constant, since every minor is sign invariant. Its gcd degree with its derivative is therefore constant. This gives a constant number of distinct complex roots of f. In disjoint small disks around these roots, continuity of the coefficients and fixed degree preserve the numbers of roots counted with multiplicity locally. Each disk consequently continues to have precisely one distinct root, of constant multiplicity. Conjugation implies that each real root stays real locally. The real roots vary continuously in increasing order.

For two nonconstant polynomials f,g the rank of their pairwise Sylvester matrix also stays constant, so their gcd degree is constant. Use disks around the union of their roots at a base point. A common root cannot newly appear nearby outside a disk that originally contained a common root. In an originally shared disk, its contribution to the gcd degree either stays at the minimum of the two fixed multiplicities or drops to zero if the roots separate. Constancy of the total gcd degree rules out every such drop. Thus coincidences between factors, and the order and labels of their real roots, are locally constant and extend across the connected base cell. Root graphs and intervening bands above it are connected, project onto the entire cell, and have constant signs for all original polynomials. Constant and identically zero specializations cause no difficulty. This proves the required lifting property using only individual and pairwise projections.

A Sylvester matrix used here has order at most 2D. Each entry has degree ≤D and norm ≤DH, allowing for derivatives. Every projection polynomial therefore has degree at most 2D² and norm at most (2D²H)^(2D), by expanding its determinant and using multiplicativity as an upper bound for coefficient norms. These bounds are independent of the number of input polynomials. The size of the finite projection family can grow without changing these bounds.

## An absolute interval at zero

Begin with D₀=2 and H₀=2²². Bound Dⱼ by 2^dⱼ with d₀=1 and dⱼ₊₁=1+2dⱼ, so dⱼ=2^(j+1)−1. Write hⱼ for an upper bound on log₂ Hⱼ. Taking h₀=22 and hⱼ₊₁=4·2^dⱼ hⱼ suffices because hⱼ≥1+2dⱼ at every step. After ten eliminations the degree exponent is 2047 and ∑ⱼ₌₀⁹dⱼ=2036. Thus h₁₀≤22·2^(20+2036)<2^2061 and the final univariate norm is at most 2^(2^2061).

Any nonzero integer polynomial of coefficient norm at most H has no positive root smaller than 1/H: strip its lowest power and compare its nonzero integer constant with the sum of the remaining terms at a root below one. Consequently the open interval (0, 2^(−2^2061)) contains no positive root of any final univariate projection polynomial. Applying the lifting property ten times shows that existence of an exceptional weighting is constant on this whole interval. Compactness and the empty face t=0 already exclude exceptional points for t sufficiently close to zero. The entire interval is therefore free of exceptional points, and the closed interval [0,η] is contained in the verified boundary neighborhood. Repeat for each of the twelve possible small sites and both graphs.

Run `python verify_coordinate_collar.py` with NumPy in the source directory. It verifies the original graph input, every template norm, and the height recurrence. The projection and the equality deduction above apply symbolically; the computation does not enumerate the projection polynomials.
