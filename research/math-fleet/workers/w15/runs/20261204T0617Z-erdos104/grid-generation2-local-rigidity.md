# Actual local rigidity of a tripartite unit-circle pattern

**Ordinary mathematical theorem.** For a specific strictly convex ordered 15-point configuration on the unit circle, consider the 19 triples indexed by (0≤ i,j≤4, 2≤ i+j≤6). There is a neighborhood of this configuration such that, if every designated triple lies on a unit circle, all fifteen points are on one unit circle. The three vertex classes are five row labels, five column labels, and five diagonal labels. The conclusion applies to actual sequences of configurations, without assuming differentiability or any bound on the relative angular drift. The full (5\times5) pattern with 19 labels and 25 triples follows as well. This fixes the *local integrability gap* left in tripartite-grid-next.md. It does not settle whether any such pattern, at the required Euclidean directions, is forced in a general dense configuration.

## Configuration and the forced missing cell

Write (s_{ij}=9+i+2j, c^0_{ij}=(i,j)/s_{ij}). Introduce real lines with normals and offsets

| Label | Normal N | Offset, in the equation N·z=offset |
|---|---|---:|
| A_i | (9+i,2i) | i |
| B_j | (j,9+2j) | j |
| E_k | (9+k,9+2k) | k |

At k=i+j, N_A+N_B=N_E and the three lines meet at (c^0_{ij}). The normals are pairwise nonparallel within and across these named families: their slopes vary strictly within each family and occupy disjoint ranges (including the vertical normal of B_0). The 15 initial **primal** points are (v_l=N_l/|N_l|), for A_i,B_j, 0≤i,j≤4 and E_k,2≤k≤6. All triple points on the unit circle are distinct and noncollinear. The normal lines in the table describe center *velocities*, not additional actual circles.

Projectively dualize the line arrangement. Let A_i,B_j,E_k now also denote their dual points. Each triple is a determinant-zero row. Use six seeds A_0,A_1,A_2,A_3,B_0,B_1. The other nine dual points are determined from these by the following two-line intersections. The notation XY means the projective line through X and Y.

| New point | Line one | Line two |
|---|---|---|
| E_2 | A_1 B_1 | A_2 B_0 |
| E_3 | A_2 B_1 | A_3 B_0 |
| B_2 | A_0 E_2 | A_1 E_3 |
| E_4 | A_2 B_2 | A_3 B_1 |
| B_3 | A_0 E_3 | A_1 E_4 |
| E_5 | A_2 B_3 | A_3 B_2 |
| A_4 | B_0 E_4 | B_1 E_5 |
| B_4 | A_0 E_4 | A_1 E_5 |
| E_6 | A_2 B_4 | A_3 B_3 |

These steps use 18 of the 19 core cells. For generic seeds, **det(A_4,B_2,E_6) is the zero polynomial** after the construction: take A_0,A_1,B_0,B_1 as a projective frame and the remaining seeds as (1,x,y),(1,u,v); form the nine meets by cross products. Two independent symbolic computations over the rational polynomial ring return zero identically for the residual: grid-generation2-projective.py and check-grid-projective-closure.py. See grid-generation2-projective.md for the frame specialization and grid-local-rigidity-review.md for the independent metric check. At the base tuple, the frame is valid, all six seeds are in the required charts, and both parent lines at every constructed point are distinct (they represent two distinct affine grid cells). Thus the construction remains well-defined there and nearby. Raw cross-products and continuity transfer a generic polynomial identity even to a base where some projective coordinates are zero. The same holds at a translated and nontrivially scaled copy of this arrangement.

In particular, an approximate arrangement near this grid whose 19 determinant residuals are (O(ρ)) can be corrected by (O(ρ)) to an arrangement satisfying all 19 rows exactly. Keep the six seeds and reconstruct the nine other points in order. In local affine coordinates, each new point satisfies two independent affine equations with residuals (O(ρ)), still (O(ρ)) after previously corrected parents are used. Inverting the two-by-two coefficient matrix costs a bounded factor near its nonsingular limit. The missing last row is exact by the polynomial identity. The reconstructed dual points represent real lines, and their unit normals and offsets change by (O(ρ)) after choosing signs continuously.

## Normalize an actual sequence of splitting circles

Assume to the contrary that realizations with at least two different centers tend to the initial tuple. Every named center tends to zero by continuity of the circumcenter. Translate one actual center to zero, keep calling the translated points (p_l), let (ρ=max_e|c_e|>0), and put (w_e=c_e/ρ). After taking a subsequence, the limiting (W_e) include zero and a vector of norm one. Set

    n_l=p_l/|p_l|,    h_l=(|p_l|²−1)/(2ρ|p_l|).

Since every point is incident with a named center, the exact equation gives (n_l· w_e=h_l+ρ|w_e|²/(2|p_l|)); in particular the offsets (h_l) are bounded. Pass to limits. The limiting lines have normals (v_l) and contain their respective (W_e). On multiplying their heights by (|N_l|), call the resulting heights (a_i,b_j,d_k). The relation among raw normals gives (a_i+b_j=d_{i+j}) on the 19 core cells. Consecutive differences of (a) and (b) agree whenever (1≤ i+j≤5) for (0≤ i,j<4). That bipartite graph is connected (the only missing pairs are (0,0) and (3,3)). Hence (a_i=a+ti, b_j=b+tj, d_k=a+b+tk). Put

    T=(a/9,b/9),    σ=t−(a+2b)/9.

Intersecting the two independent row and column lines now gives exactly (W_{ij}=T+σc^0_{ij}). The normalization forces (σ≠0). The limiting auxiliary line arrangement is thus an affine translate and scaling of the grid, so the preceding projective reconstruction applies.

The residuals of its 19 concurrency determinants are (O(ρ)), since there is an approximate common point (w_e) of bounded norm with all three line residuals (O(ρ)); expand the determinant after replacing its offset column by residuals at that point. Correct the auxiliary lines to exact concurrence, writing (ñ_l,h̃_l,w̃_e) for their normals, offsets, and cell vertices. The first two differ from (n_l,h_l) by (O(ρ)). The vertices differ from (w_e) by (O(ρ)) as well, by intersecting the uniformly transverse row and column lines. Divide all differences by (ρ) and pass to a subsequence. Denote their limits by (a_l',b_l',d_e'), respectively. Both normals are unit; subtracting their squares implies (a_l'· v_l=0), so (a_l'=κ_l Jv_l) for a quarter-turn J. Subtract the exactly concurrent line equations from the actual circle equations to obtain

    v_l·d'_e = b'_l − κ_l Jv_l·W_e + |W_e|²/2.

This step does not assume that the original (p_l−v_l) are (O(ρ)). Only the discrepancies from the reconstructed moving arrangement need that bound.

## Contradiction from the explicit real stress

On each fixed line write (s_{el}=Jv_l· c^0_e); (v_l· c^0_e) is fixed across its cells. Substitute (W_e=T+σc^0_e). The component (v_l· W_e) is constant per line, and (Jv_l· W_e=Jv_l· T+σs_{el}). After collecting a free constant and a free linear coefficient per line, and dividing by (σ²), the necessary equations become

    v_l·d_e = G_l + K_l s_el + s_el²/2.

They are precisely the inconsistent system in convex-order-and-linearization.md. For completeness: multiply by (L_l=|N_l|), put (u_{el}=JN_l· c^0_e), and eliminate (d_e) by adding A and B equations and subtracting E. Multiply by (s_{ij} b_{ij}), where (b_{ij}) is the coefficient of (X^iY^j) in ((X−1)^2(Y−1)^2(X−Y)^2), and sum. Its nonzero support is exactly the 19 core cells. Sum and first moments of (b_{ij}) vanish along every row, column, and diagonal, killing all free line constants and linear terms because (s_{ij}) and (s_{ij}u_{el}) are affine on the relevant line. The remaining forced sum is nonzero: the contribution coefficient of (1/√233) from A_4 is (233²/3315), and none of the other squared normal lengths is divisible by 233. The corresponding radical is independent of the field generated by the other square roots. This contradicts the necessary equations and proves the local assertion.

If all 25 cells on 19 labels are prescribed, the result first gives a common circle for all row and column labels and the five core diagonal labels. The remaining circles must also be that circle: the alternate unit center through any corresponding row/column pair stays away from the common center, because the limiting points are distinct and not antipodal. Every remaining diagonal label then lies on the same circle.

**Limits of the result.** The theorem is local to an explicit Euclidean configuration; rank and polynomial closure alone do not exclude all realizations of the abstract grid. The stress uses the actual metric lengths, not just the incidence table. There is no demonstrated reduction from arbitrary ε-dense unit-circle configurations to a neighborhood of this grid. Even an integer-grid extraction theorem would require the appropriate additive labels, ambient density, and control of Euclidean geometry. This is not a proof, a formal submission, or a prize claim for the unrestricted conjecture.
