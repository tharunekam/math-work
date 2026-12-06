# Strict sparse halves for every two-valued weighting of Vega16

Let w be any normalized real weighting on the original sixteen-vertex Vega graph. Suppose the positive vertex weights take at most two distinct values. Then there is a half of unordered cost at most 1/50. Equality holds precisely when the positive induced subgraph is a complete cyclic five-class blow-up with each class of mass 1/5.

On all 268 supports outside the Vega13-map cover, write μ for the least positive vertex weight. The following explicit physical upper bound holds for every such weighting:

    minimum half cost ≤ 1/50 − (7/1072) μ².

The 65,268 remaining supports already have the arbitrary-weight inequality and its full equality characterization by homomorphism. This theorem closes the two-valued case on every support, including cases with many zero coordinates, all positive ratios, and equal positive weights.

## Exhaustion and physical interpolation

For each residual support S and each nonempty proper subset H, give H the larger weight and S−H the smaller one. This gives 2,432,488 ordered label assignments. Actual edge-preserving isomorphisms between the 268 induced subgraphs yield 68 representatives. Automorphisms within each representative reduce the count to 479,782. The verifier checks each isomorphism in both directions on every pair of occupied vertices and checks that the chosen partitions cover the entire orbit space.

Homogenize each half. At ratio p/q assign weight q on H and p on S−H. Its total mass is T. A stored endpoint policy fills a subset, then completes the half at a single pivot. Write Y for twice this selected vector. Every certificate checks 0 ≤ Y ≤ 2w and ΣY=T. For two parameter values i and j put

    A = 4Tᵢ² − 50 E(Yᵢ),
    B = 4TᵢTⱼ − 25 Σ_{uv∈E} [Yᵢ(u)Yⱼ(v) + Yⱼ(u)Yᵢ(v)],
    C = 4Tⱼ² − 50 E(Yⱼ).

For nonnegative coefficients λ,ν, half of λYᵢ+νYⱼ is feasible for the combined unnormalized weights. The margin polynomial is Aλ²+2Bλν+Cν². The minimum normalized edge cost is bounded above by this explicit half’s cost.

For 479,304 partitions a single interpolation from ratio 0 to ratio 1 suffices. The remaining 478 use 980 explicit closed intervals, with interior knots only at 1/3, 1/2 and 2/3. Their endpoints and physical masks/pivots are recorded. At ratio zero a strict inequality is not needed; it defines the boundary of the positive two-value problem. The zero-weight boundary itself occurs in the independent support census.

The unnormalized light mass of each light vertex is pᵢλ+pⱼν. To obtain a uniform quantitative saving, minimize the ratio of the margin polynomial to its square. For pᵢ=0,pⱼ>0 complete the square in λ/ν. For both p positive restrict to pᵢλ+pⱼν=1 and check the endpoints and, when it lies in that interval, the quadratic stationary point. All inputs are integers. The least coefficient returned across all chosen interpolation pieces is 175/134. Dividing by 200 to restore unordered half energy gives precisely 7/1072. This constant is the certified bound for the displayed choices of physical policies.

Run `node verify_vega16_two_weights.mjs` beside the two certificate JSON files. The calculation checks 2,432,488 original assignments through isomorphism orbits, every physical upper bound, and the complete interval coverage.
