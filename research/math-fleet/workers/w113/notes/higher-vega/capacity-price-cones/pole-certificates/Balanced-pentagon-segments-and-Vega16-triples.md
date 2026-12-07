# Sparse halves along two balanced pentagons, and across three in the original Vega16 graph

Let β(w) be the minimum of the unordered edge sum Σ_{uv∈E} fᵤ fᵥ over 0 ≤ f ≤ w and Σ f = 1/2, where Σ w = 1. For an induced pentagon C let u_C assign mass 1/5 to each vertex of C and zero elsewhere.

## Any two pentagons in any triangle-free graph

For every pair C,D and every t in [0,1], the weighting w=(1−t)u_C + t u_D satisfies β(w) ≤ 1/50. The following alternatives give the equality cases and a quantitative bound on all other segments.

* If the union of the two cycles is a complete blowup of a five-cycle, with each cycle meeting each fibre once, then β(w)=1/50 throughout.
* If the cycles are disjoint and their ten vertices induce the Petersen graph with the two marked cycles joined by its star matching, put u=min(t,1−t). Then β(w)=(2−4u+8u²)/100. For 0<t<1 equality occurs precisely at t=1/2.
* For every remaining pair, β(w) ≤ 1/50 − 3t(1−t)/100. In 19,901 of the 25,531 labeled interaction matrices the coefficient 3 improves to 4. The two endpoints of every segment have β=1/50.

To see the physical normalization, use ten possible optimal vectors z on each pentagon. Two nonadjacent sites take doubled weight 2, one additional site neighboring exactly one of those two takes doubled weight 1, and other sites receive zero. A physical half of u_C is z/10, with unordered energy 1/50. For completeness, all half-polytope endpoints have two full sites and one half-full site in the original uniform capacities. Adjacent full sites already cost at least 1/25. If the full sites are nonadjacent, the half-full site has at least one full neighbor because a pentagon has independence number two. Minimizing at an endpoint is valid: moving mass between two partly occupied sites makes the edge energy affine or concave on the feasible segment, so one can reach an endpoint without increasing energy.

Index each pentagon in cyclic order. The 5-by-5 matrix of actual adjacency from C to D has independent row supports in D. Adjacent rows have disjoint supports because G is triangle-free. These conditions also hold when two physical sites coincide between the two pentagons, as the diagonal of the original graph is zero. The checker enumerates every labeled matrix satisfying these conditions: each row is empty, a singleton or one of the five independent pairs; the final row must also be disjoint from the first. It tests the 100 ordered combinations of actual optimum halves on each matrix. The least integer cross value q=z_Cᵀ A z_D is zero for 19,901 matrices, one for 5,610, and four for 20. Interpolating the two halves yields unordered energy

    1/50 − (4−q)t(1−t)/100.

In ten of the twenty critical matrices every row is the two-neighbor set of a uniquely identified site in the other pentagon and these sites form a cyclic isomorphism. Each physical vertex common to the cycles receives the same color: its neighborhood in the reference pentagon determines that color uniquely. All five consecutive fibre pairs are complete on the union. Each interpolated weighting has mass 1/5 in each fibre, so projection to the balanced five-cycle gives the exact minimum. The other ten critical matrices are permutation matrices that send neighboring sites to nonneighboring sites. The cycles are disjoint, since a shared vertex has degree two to the other cycle. They therefore induce the Petersen graph.

For the Petersen case, symmetry interchanges the two cycles. Scale the physical amounts by ten, so that five capacities are 2(1−u), the remaining five are 2u, and a half has total five. Again an optimum has at most one partially filled site. The software checks every full-site mask and partial site throughout its entire interval of feasibility; this gives 3,020 feasible endpoint families, including degenerate intervals. The difference between each endpoint's quadratic energy and 2−4u+8u² is nonnegative at both interval ends and at every interior quadratic minimum. All 6,050 evaluations are exact integer comparisons at rational points. With the explicit labeling in the verifier, full-site mask 244 and partial site 0 attain this polynomial throughout 0≤u≤1/2.

## Every three-pentagon simplex in original Vega16

For any three distinct induced pentagons C₁,C₂,C₃ of Vega16 and nonnegative λ₁+λ₂+λ₃=1, the normalized capacity w=Σλᵢu_Cᵢ satisfies β(w)≤1/50. With all coefficients positive, equality holds precisely when the occupied pentagons form a common complete balanced five-cycle blowup. Otherwise

    β(w) ≤ 1/50 − min(λ₁λ₂,λ₁λ₃,λ₂λ₃)/100.

On boundary faces use the two-pentagon statement above. Repeated cycles reduce by combining their coefficients.

The original 16-vertex graph has 158 induced pentagons. Its 12,561 unordered pairs including doubles have 4,331 least cross costs of zero, 6,670 of one and 1,560 aligned five-cycle interactions. The Petersen alternative does not occur on this graph. Among all 644,956 unordered triples, 4,544 exhibit the common complete blowup; the checker constructs its coloring on the physical union and verifies every adjacency and fibre mass of each generating pentagon. For 640,396 additional triples it finds one joint choice of optimum endpoint halves for which all three cross values are at most four and at least one is at most three. Interpolation with the chosen barycentric coefficients yields the stated strict deficit. For the final 16 triples the replay gives two explicitly listed joint choices and positive integer multiplicities. Each of the three mean cross costs is at most 36/11. Their three deficits sum to at least (8/11)(λ₁λ₂+λ₁λ₃+λ₂λ₃)/100, which exceeds the claimed bound. The average is over feasible halves at the same w, so some realized half has at most the mean energy.

Run `node verify-balanced-pentagon-pairs.mjs` for the general interaction census and the exact Petersen envelope. Run `node verify-vega16-pentagon-triples.mjs` for the original graph, the complete three-cycle census and the 16 physical two-policy certificates. The second verifier imports the adjacency from the original Vega16 source and checks all sixteen neighborhood masks before enumerating pentagons.
