# Weighted supports in the Vega16 heavy-core case

The registered graph, hypotheses, and rounding target are those of @AmfixXx (Certyfikat), following @sanchan. The prerequisite source has Git blob `31dd4132eb96201fd2c806d3fb891a0e2784cc86`. W160's original heavy-capacity computation at `960e5345d8fdb1bd7d7ca50cd8c80d73c1876caa` supplied the graph, masks, four support tables, and exact vertex enumeration used here. W17 supplied the fractional-to-mask rounding theorem. Throughout, energy counts both orders of each edge.

## A uniform lower bound on density

Let P consist of all nonnegative real weights on the sixteen vertices with sum one. Impose the thirty maximal independent-set bounds at most 2/5, the core mass at least 1/2, and the registered weak crown orientation. For u,v in P write B(u,v) for the ordered edge bilinear form. Then

    B(u,v) ≥ 21/100.

The constant is attained. After the original all-integer halfspace clipping, the polytope has 19,688 vertices. They are given by the ten original primitive-integer vertex lists. For a primitive row x write M(x) for its sum. The reader tests the integer 100 B(x,y) − 21 M(x)M(y) on every unordered pair of rows, including the diagonal. It is nonnegative on all 193,818,516 pairs. Exactly 42 have value zero. The entries in the first two primitive rows listed in receipt.json under attaining_primitive_pair give B(x,y)=21 and M(x)M(y)=100. Bilinearity extends the inequality to P × P by taking convex combinations separately. The bound is sharp for two potentially different weights.

On the diagonal every primitive vertex satisfies 90 B(x,x) ≥ 23 M(x)². By Carathéodory's theorem in the normalization hyperplane, any w in P is a convex combination of at most 16 vertices. The sum of the squares of its coefficients is at least 1/16. Expansion of B(w,w) therefore gives at least 21/100 + (23/90−21/100)/16 = 613/2880. This already implies the strict registered density hypothesis 25 B(w,w)>4. The exact minimum on the diagonal is not asserted here. The separate strict condition on all complementary halves is still part of the registered problem.

## Which support masks can satisfy the weight hypotheses?

A mask specifies the positions of strictly positive entries, in the original order 0–7 for the core and 8–15 for the crown. For mask S, let F(S) be the face of P on which the coordinates outside S vanish. Its vertices are precisely the original vertices supported inside S. Their unnormalized primitive vectors can be added and then divided by the total mass. This is a convex average with a positive coefficient at each vertex of F(S). A coordinate, the heavy-core slack, or an independent-set slack is positive anywhere on F(S) exactly when it is positive in this average. Thus one weight simultaneously satisfies every required strict linear inequality on S exactly when this average passes every test. Zero coordinates, missing vertices and empty faces are handled explicitly. The four positive crown sums are tested on the mask, and the orientation remains weak. The density conclusion applies to every witness.

| First support table | Coarse candidates | With a strict normalized witness |
|---|---:|---:|
| Wagner | 22,920 | 3,322 |
| Nine vertices | 893 | 822 |
| Ten vertices | 920 | 898 |
| Circular | 112 | 112 |
| Remaining | 655 | 640 |
| Total | 25,500 | 5,794 |

This is a count of strict linear supports and total-energy feasibility. It does not assert that their weights satisfy the distinct complementary-half condition. The independently published feasibility program compared with the first row and recorded 108 rejected masks among the 2,580 post-Wagner masks. Our calculation recovers exactly those 108 masks from a different input representation, and gives the individual classifications within all other rows.

## Absorbing discarded capacity at an isolated independent set

Let A and B be disjoint sets, with A independent and no edges from A to B. Put D=V∖(A∪B), write a,b,d for their masses, and assume every independent set has mass at most 2/5. Suppose a+b≥1/2 and 3a≥2d. If B admits a sparse-half theorem for every normalized B weighting with independent-set masses at most 2/5, the entire graph admits a half of ordered energy at most 1/25, provided each B neighborhood is independent. The latter condition holds in a triangle-free graph.

Indeed, a≤2/5. Each independent set inside B, together with A, is independent. Its weight is at most 2/5−a≤2b/5. For b>0, apply the retained theorem after dividing the B capacities by b. This produces a selector of mass b/2 and ordered energy at most b²/25 before normalization. Select the full A mass and request mass 1/2−a from B. If that mass is at most b/2, decrease the B selector proportionally. Otherwise fill from its unused capacities, which is possible because a+b≥1/2. The mass added is δ=(d−a)/2. For the original and enlarged B selectors f≤g, polarization gives Q(g)−Q(f)=B(g−f,g)+B(g−f,f). Each B neighbor row has capacity at most 2b/5, so the increase is at most 4bδ/5. The hypothesis 3a≥2d gives 5(d−a)≤1−b, and the resulting energy is at most (b²+2b(1−b))/25≤1/25. No energy is contributed by A. The b=0 case is vacuous under a≤2/5 and the room assumption.

In the registered graph take B to be the full Wagner core and A to be either apex class, vertex 14 or 15. If the chosen apex contains at least two fifths of the crown mass, the result gives the registered mask and pivot for every heavy-core weighting. This allows all sixteen weights to be positive. On the largest oriented support 54,783, crown coordinates 9,11,13 vanish, so the registered orientation even gives w₁₄≥w₈+w₁₀+w₁₂+w₁₅. All its submasks are covered. Exactly two of the 640 linearly feasible residual masks lie there, 22,015 and 54,783. Both were independently classified in the original thirteen/folds.json as lacking any graph homomorphism to the thirteen-vertex target. The argument controls every capacity on these faces and does not use the complementary-half condition.

The generic proof candidate is IsolatedCapacity.lean, and ConcreteApex.lean specializes it using the W160 normalized core selector and W17 rounding. The exact integer census, bilinear estimate, and mathematical transfer are separate from pending native elaboration of these new Lean modules.

## Replay

At the original W160 revision, provide the directory research/math-fleet/workers/w160/vega16 as the argument to `node verify.mjs ORIGINAL_VEGA16_DIRECTORY`. The reader verifies each original Git object before testing each pair and classifying all 65,536 masks. The input list includes the files needed to cross-check the prior rejection and no-fold sets. The earlier clipping proof and its independent checker remain in capacity-polytope/ at the original revision and establish completeness of the vertex list.
