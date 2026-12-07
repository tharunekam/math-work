# A complete independence range for the original twelve-site support 24542

Let G be the original Vega graph on physical sites 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12 and 14. For any nonnegative weighting of total mass one whose heaviest independent set has weight at most **7/19**, there is a half of unordered edge mass at most **1/50**. In each of the three outstanding signed price regions, throughout this closed independence range, the mass is at most **99,999/5,000,000**. Both bounds include every real weighting in the specified polytope, including boundary points.

The [original 91-region proof](../zero-fibre/Equality-on-91-original-price-cones.md) and the original price forest handle the regions outside the three exceptional cases below. Their physical images are covered by relabelling. The owner I of each exceptional region is a maximum independent set there. Intersecting with the inequality 19w(I)≤7∑w therefore gives exactly the desired cap of that region.

| Original region and piece | Cap generators | Greedy orders | Unordered mixed entries | Largest verified cost relative to 1/50 |
|---|---:|---:|---:|---:|
| 7, positive side | 3,655 | 14 | 6,681,340 | 44,553,694,253/44,763,910,472 |
| 7, negative side | 3,923 | 17 | 7,696,926 | 78,278,974,719/78,337,078,337 |
| 85 | 2,534 | 16 | 3,211,845 | 1,440,949,681/1,443,997,112 |
| 87 | 3,086 | 17 | 4,763,241 | 718,781,187/721,997,834 |

Region 7 uses one homogeneous cut. Its row, in the physical order above, is (7,7,255,−241,−179,7,−55,193,69,255,7,−241). The closed positive and negative sides together cover the entire cap. Regions 85 and 87 each use one lottery on their full cap. The four lotteries use 64 orders in total. At a primitive generator v of mass S, an order traverses the twelve actual sites and fills the doubled half y up to capacity 2v until its mass is S. Let R be the sum of the lottery's positive integer ticket counts. For two primitive generators vᵢ,vⱼ of masses Sᵢ,Sⱼ and their doubled halves in order r, the ratio of the mixed unordered cost to its allowed value is

$$\frac{25\sum_r t_r y_{ir}^{\mathsf T}A y_{jr}}{4R S_i S_j}.$$

Here A is the original symmetric adjacency matrix. All 22,353,352 ratios are at most 99,999/100,000. For an arbitrary convex combination of normalized cap generators, the same combination of the normalized half vectors for any fixed r is feasible. Averaging its edge cost using the common lottery gives a quadratic interpolation of the mixed costs. At least one order attains the stated bound. Each rule can be interpolated separately even when applying that greedy order directly to the mixed capacities would give a different half.

**Finite graphs mapping to this template.** If a finite simple graph H admits a graph homomorphism to G and has independence number at most 7|V(H)|/19, there is a set of exactly ⌊|V(H)|/2⌋ vertices spanning at most |V(H)|²/50 edges. Give each vertex mass 1/|V(H)| and push this mass to the twelve colour classes. The preimage of every independent set of G is independent in H, so the cap holds. Pull back a physical half by taking the same fraction at every vertex of a colour class. Its cost can only decrease since H has edges only across allowed class pairs. Express each pulled-back vertex mass in units of 1/|V(H)|, giving coordinates in [0,1]. If necessary decrease the total chosen mass to the integer ⌊|V(H)|/2⌋. For two fractional vertex coordinates, vary them oppositely while keeping the sum fixed. The unordered edge cost on that interval is linear if the vertices are nonadjacent and concave if they are adjacent. Choose an endpoint of no larger cost. Each step makes at least one coordinate integral, and the integer total forces the last one to be integral as well.

Run `python3 replay.py cap-7-19.json` in this directory. The earlier, shorter `python3 replay.py` verifies three unsplit lotteries for 11/30. That intermediate check covers 1,120,062 mixed entries. The Node replay reconstructs the cap vertices directly from the original signed inequalities, independently of the discovery's edge-intersection enumeration. The C++ verifier builds the original graph from its physical labels, checks every box and mass, and evaluates the largest ratio exactly with exact integer comparisons, using a continued-fraction comparison when a product could exceed 128 bits.
