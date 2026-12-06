# Three column folds and a complementary-half neighborhood for the 16-vertex Vega graph

The canonical statements H1 and H2 are in upstream reduction Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.lean, commit 7b2cbcb9fa3876e604f4a55078052855c56cbf6f, original Git blob 31dd4132eb96201fd2c806d3fb891a0e2784cc86. The adjacent verbatim source copy is checked by SHA-256. All costs below count each unordered edge once. The registered ordered form is twice that cost.

## Column folds

Write the core as A0,A1,A2,B0,B1,B2,C0,C1, followed by the eight registered exterior vertices. Core edges are precisely AᵢBⱼ for i≤j, BⱼCₖ for j≤k, and CₖAᵢ for k<i. All vertices within one block have identical exterior neighbors. In the native 13-vertex host the block sizes are 2,2,1. Make a map by keeping the exterior, mapping C to its single target and mapping the initial a or b levels of A or B to their respective first target levels. For a half s on the original sixteen vertices, the following are the exact differences E16(s)−E13(pushforward(s)); letters in the polynomial denote selected masses.

| (a,b) | Difference |
|---|---|
| (2,2) | A1·C0 − A1·B0 − B1·C0 |
| (1,1) | B1·C1 − A2·B1 − A1·C1 |
| (1,2) | A1·B1 − A1·C1 − B1·C0 |
| (2,1) | A1·C0 + B1·C1 − A1·B0 − A2·B1 |

The first two differences cannot simultaneously be positive for any one physical half. Positivity of the first forces A1>B1, and positivity of the second forces the reverse inequality. For any particular host half of the pushed weighting, its three nontrivial fibers split over three closed intervals of permissible capacities. The original energy difference is separately affine in these three split coordinates, so its minimum occurs at one of the eight corners. This lifts a particular sparse host certificate whenever its eight-corner minimum is no greater than the available host margin. The host theorem may supply different halves under different folds; one cannot interchange that existential choice with the comparison of the two differences.

For the first fold there is a direct sign test. Let a,b,c be the selected masses of the respective doubled fibers. Put x=max(0,a−w(A0)) and y=max(0,c−w(C1)), the least values of A1 and C0. If either is zero, a nonpositive lift exists. Otherwise choose B0=z in [max(0,b−w(B1)), min(b,w(B0))] to maximize z/y+(b−z)/x. A nonpositive lift exists exactly when this maximum is at least one. Indeed positivity of the two selected masses lets one divide the first defect by A1·C0, and increasing either denominator can only reduce the favorable ratios. Choosing an interval endpoint in the stated direction suffices.

## An open light-core regime

Let P={exterior 1,3,5,6} have mass u≤1/2 and put d=1/2−u. It is an independent set. If each of the three core blocks has capacity at least d, taking P and d from any one block costs exactly d times the weight of that block's sole neighbor in P (respectively exterior 3, 1, 5). On the light-core hypothesis its total mass is at most 1/2. Hence 3d≤1/2, u≥1/3, and the least of these three costs is at most u(1/2−u)/3≤1/54<1/50. Each half can be filled through a single partial pivot in that block.

## A uniform neighborhood excluded by the complementary-pair condition

Let u be the uniform 1/16 weighting. For every w with nonnegative coordinates, sum one and L1 distance δ≤7/125 from u, some original mask/pivot half has combined unordered cost with its complement at most 1/25. No assumption on the weight of the core is needed. Under the registered strict complementary hypothesis every such weighting is therefore excluded.

Take the six distinct unlabelled bisections encoded in the receipt. At u each of their two color classes has eight vertices, and precisely eight of the graph's 41 edges have endpoints of the same color. The combined cost in each case is 8/256. Put t=δ/2. If t>0, let positive transfers receive proportions (wᵢ−uᵢ)₊/t and relinquish proportions (uⱼ−wⱼ)₊/t. Taking their outer product represents w as a convex combination of u+t(eᵢ−eⱼ). The endpoints are genuine nonnegative capacities because t≤1/16. On each such atom, transport t units of the relinquishing vertex's original color to the receiving vertex; both color masses remain exactly 1/2 and together they equal the atom. Interpolating each color allocation using the same convex coefficients gives a feasible complementary pair for w for each bisection.

To bound the average cost over the six bisections it suffices to bound all polarized mixed costs between two transfer atoms. Write h=16t=8δ. For Cⱼₖ the number of cuts assigning j,k the same color, adjacency M, and transfer (i,j), let Lᵢⱼ=∑ₖ(Mᵢₖ−Mⱼₖ)Cⱼₖ. For atoms (a,b),(c,d), 3,072 times the polarized mean combined cost equals

96 + h (Lₐᵦ+L𝒸𝒹) + h² Cᵦ𝒹 (Mₐ𝒸−Mₐ𝒹−Mᵦ𝒸+Mᵦ𝒹).

The exact verifier checks 32,896 transfer-atom pairs, including all zero transfers. The maximum linear coefficient and the maximum of linear plus quadratic are both 60. Since 0≤h≤1, linear plus h times quadratic is bounded by both endpoints' common upper bound 60. Thus the mean combined cost is at most (96+60h)/3072 = 1/32+5δ/32 ≤1/25. At least one actual bisection supplies the bound.

Finally move a half allocation along a direction eᵢ−eⱼ until at least one of two fractional coordinates reaches its box boundary. The coefficient of the squared displacement in the combined unordered cost is −2Mᵢⱼ≤0. At least one of the two boundaries has cost no greater than the initial allocation. Repetition produces a saturated-mask/single-pivot half of the registered form. If every coordinate is saturated, choose any unselected positive-capacity vertex as the zero remaining pivot. This proves the assertion with the precise canonical quantifiers.
