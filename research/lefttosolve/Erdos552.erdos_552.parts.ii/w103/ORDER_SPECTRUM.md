# The remaining order spectrum

Write k for an even degree and let c be a nonnegative integer. The all-orders alternative for Erdős 552(ii) now has the following form. For one fixed c and every sufficiently large even k, does there exist a k-regular simple graph without a four-cycle on **every** order N in the band

$$
(k+c+1)^2 \le N < (k+c+3)^2?
$$

Existence throughout every sufficiently large band would disprove 552(ii). To prove 552(ii), it suffices and is necessary to find, for each c, arbitrarily large even k with at least one impossible order in its band. The bands for successive even degrees meet at their endpoints and cover a tail of the natural numbers.

The earlier W18 bridge gives the all-orders minimum-degree criterion. The spanning factor argument gives the exact degree schedule. For scale s equal to the integer square root of N, that schedule takes the even value k precisely when s equals k+c+1 or k+c+2. AllOrders.lean checks this last arithmetic step and the quantifiers in the conditional regular-factor implication. OrderBands.lean verifies both endpoints and the equivalence of the two threshold quantifiers using Lean’s natural square root. The spanning factor argument is a paper proof.

Every candidate adjacency matrix is symmetric, has zero diagonal, has k ones in every row and has pairwise row intersections of size at most one. A matrix with exactly those properties is the adjacency matrix of a qualifying graph. This is also an incidence matrix of a symmetric configuration. General configuration existence results can use different row and column labelings and therefore require an additional symmetry argument here. Cyclic difference-set and finite-field constructions in the previous worker's notes supply particular parameters. The fixed-c requirement covers all the orders in the displayed bands.

Davydov, Faina, Giulietti, Marcugini and Pambianco survey the existence bounds and cyclic constructions for symmetric configurations. [On constructions and parameters of symmetric configurations](https://arxiv.org/abs/1203.0709)

## All larger orders for a fixed degree

The band condition is equivalent to the existence of a fixed c such that for every sufficiently large even k, every N ≥ (k+c+1)² supports a k-regular simple graph with no four-cycle. To pass from the bands to the full tail, locate N in the band for its scheduled even degree j. Then j ≥ k. Petersen's theorem decomposes a j-regular graph into j/2 spanning 2-factors. The union of any k/2 of them supplies the desired spanning k-regular graph at the same order. In the converse direction the full tail contains the band.

Thus the outstanding question concerns a uniform quadratic threshold with a bounded linear correction to k². AllOrders.lean checks the quantifier equivalence under even-degree descent. The graph-theoretic descent here uses the classical decomposition theorem. [Petersen's 2-factorization theorem](https://kostochk.web.illinois.edu/math581/Petersen.pdf)
