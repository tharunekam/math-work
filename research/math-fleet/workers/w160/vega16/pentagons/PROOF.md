# Complementary halves on convex hulls of Vega16 pentagons

An induced pentagon has five edges and uniform capacity 1/5 on its five vertices. There are 158 such supports in the registered graph. The certificate supplies 82 polytopes spanned by these capacities, with the uniform 16-vertex capacity as an additional vertex in some polytopes. Each polytope has a single collection of compatible complementary halves. On its convex hull the combined ordered energy is at most

    2/25 − (7/400)t,

where t is the coefficient of the uniform 16-vertex vertex (zero when absent). The bound applies to every convex representation using the indicated vertices. Paired rounding produces the mask and one pivot in the registered H2 hypothesis. A single sparse half also follows by choosing the less costly side and using W17's original rounding theorem.

## Finite proof

Use integer coordinates of total mass 80. On a pentagon give 16 to each vertex and choose a half with 16 on two vertices and 8 on a third. On the uniform profile give 5 to each vertex and choose eight whole vertices. Write sᵢ for the chosen side, rᵢ for its complement and B for the ordered edge bilinear form. The exact pair of halves at a pentagon has total energy 512 and the uniform pair has energy 400, both in units of 1/6400. Let bᵢ be the corresponding integer 512 or 400.

For every two vertices of the same listed polytope the verifier checks 2(B(sᵢ,sⱼ)+B(rᵢ,rⱼ)) ≤ bᵢ+bⱼ. If the convex coefficients are λᵢ, select the two halves by interpolating their two endpoint vectors. Multiplication by λᵢλⱼ, summation over all ordered pairs, and ∑λᵢ=1 give the asserted affine bound. All selectors retain half the mass and agree with the capacities when added. This argument uses nonnegative convex coefficients and works on boundaries and overlaps.

The 217,059 finite checks include the diagonal of each polytope. The largest polytope contains 102 distinct pentagons. Twenty-five polytopes have affine dimension 15 in the normalization hyperplane, with up to 68 pentagons and the uniform weighting. Every one of the 158 pentagons occurs. Exactly 144 are connected to the uniform vertex by these polytopes, including all 43 pentagons whose straight segment toward uniform satisfies the registered strict core condition and nonstrict crown orientation on its interior.

A full-dimensional example in regions.json has integer capacities totaling 13,520, core mass 9,272, maximum independent mass 5,401, positive weight at every vertex, and ordered energy 66,003,490 before normalization. The finite checker recomputes its entire independence bound and verifies the crown order and strict density inequality. All vertices of this full-dimensional polytope appear with positive coefficients in the example. Its certified complementary half contradicts the remaining strict paired obstruction.

For an arbitrary normalized capacity v at total variation distance D from an interpolated weight with uniform coefficient t, simultaneous transport increases the paired energy by at most D−D²/2. Thus the same exclusion holds if D−D²/2 ≤ (7/400)t. The argument is in ../two_weight/CutTransport.lean and ../two_weight/PairedRounding.lean.

Run `python3 verify.py` from this directory. The graph comes from the worker's canonical Vega16 graph audit. The union is a regional result. Coverage of the entire registered H2 domain remains open.
