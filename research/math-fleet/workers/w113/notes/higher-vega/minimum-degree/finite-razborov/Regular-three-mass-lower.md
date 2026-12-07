# Three ground masses suffice for a lower certificate

For the regular Vega capacities from [Regular-all-indices.md](Regular-all-indices.md), every half has an endpoint minimizer with doubled integer masses. The following lower bound depends only on the three ground block totals and the exterior selection. It allows direct exhaustive certificates at indices for which enumerating masks of all \(3i+7\) sites is impractical. The separate dynamic program remains an exact evaluator at every index even if this faster relaxation were to lose at a larger index.

Let \(x,y,z\) be the doubled masses selected in the three ground blocks \(A,B,C\). An edge between positions \(A_j,B_k\) occurs for \(j\le k\); between \(B_j,C_k\) for \(j\le k\); between \(C_j,A_k\) for \(j<k\). For any fixed pair of block totals, fill the first block as late as its capacities allow and the second as early as possible. Moving the first mass later or the second earlier cannot increase the pair's edge sum. Denote the resulting minimum by \(P_{AB}(x,y)\), with the analogous two other pair prices. Even though the three extremal orders can conflict, their sum is a valid lower bound:
\[
Q\ge P_{AB}(x,y)+P_{BC}(y,z)+P_{CA}(z,x).
\]

Independently, every triple of positions across the three blocks spans at least one of those inter-block edges. Indeed \(j_A>j_B>j_C\) makes \(j_C<j_A\). Multiply by the three selected masses and sum. This gives \(zQ_{AB}+xQ_{BC}+yQ_{CA}\ge xyz\), hence
\[
Q\ge\min(xy,yz,zx).
\]
The conclusion also holds when a block mass is zero. Thus the maximum of the two displayed lower bounds is valid.

The complementary ground selection supplies two more bounds with the same calculations. Let \(W_g\) be the doubled ground capacity of block \(g\), and \(\lambda_g\) its common original-unit degree within the ground graph. Regularity gives \(\lambda_g=d-w(h_g)-w(h_{g+3})\) because the two exterior neighbors are constant across each block. Consequently
\[
Q(x)-Q(W-x)=2\sum_g\lambda_g x_g-\sum_g\lambda_g W_g
\]
for the two actual complementary ground selections. Evaluating the first two bounds on the complement and adding this linear correction gives the other lower bounds. The finite verifier takes their maximum.

For fixed ground totals the outer problem is an eight-coordinate box of fixed total mass. The two-coordinate exchange again reduces it to a full set and at most one partial outside pivot. All ground-to-exterior edges depend only on \(x,y,z\), so this reduction preserves their exact linear price and never increases the exterior quadratic. Each exterior choice contributes a constant and three linear coefficients. For efficiency, options with the same exterior total are removed when another affine function is everywhere no larger at the admissible ground totals. The minimum of the difference of two affine functions on \(0\le x_g\le W_g,\ \sum x_g=s\) is obtained by greedily filling the three coordinates in order of their coefficients. This pruning has no effect on the computed lower bound.

The exact test ranges over all doubled integer triples in the corresponding boxes, verifies the envelope above, and compares its minimum with an explicitly feasible half or the independent index-two enumeration. Equality in this relaxation proves the actual minimum, since the lower bound covers all physical endpoints while the candidate attains it.
