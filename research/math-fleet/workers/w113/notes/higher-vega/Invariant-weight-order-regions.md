# Sparse halves for invariant Vega16 weights in 4,048 order regions

On the original sixteen-vertex graph, let a normalized weighting be invariant under all automorphisms and let μ be its smallest vertex weight. In each of the 4,048 registered orbit orders, a physical half has unordered edge cost at most

    1/50 − (297/3400) μ².

The complete automorphism group has order four. Its seven vertex orbits, in certificate order, are (0,5), (1,4), (2,3), (6,7), (8,9,11,12), (10,13), (14,15). An order indexes the permutation of seven orbit indices in decreasing per-vertex weight. Order IDs use zero-based lexicographic permutation order. Equal weights may take any consistent order.

Let S_i be successive unions along the order and m_i their per-vertex weights; put m_8=0. The weighting is the convex combination of the normalized uniform weights on S_i with coefficients |S_i|(m_i−m_{i+1}). A registered bisection replaces an edge by its arithmetic midpoint, with two child simplexes covering the parent. Each terminal vertex has a nonnegative half-selector dominated by its capacity. The degree-two unordered energy on an affine mixture is bounded by the 28 actual diagonal and polarized original-edge controls at the seven corners.

For the quantitative conclusion, the smallest vertex weight is linear throughout each simplex: every corner attains its minimum at every vertex in the last orbit. Write f_i for this floor at a terminal corner and d_i for the shortfall of its pure selector energy from 1/50. The mixed shortfalls are nonnegative. The total shortfall is at least Σᵢ d_i λ_i². Exact Cauchy–Schwarz on the corners with f_i>0 yields μ²/(Σᵢ f_i²/d_i). The recorded constant is the least such continuous bound over all verified leaves.

The attached Python checker enumerates the group from the original adjacency rows, reconstructs the nested real-weight domains and actual midpoint substitutions, and verifies all 213,220 integer controls on 7,615 terminal simplexes, including each pure margin. It does not invoke Lean or an optimizer. Run `python verify_invariant_orders.py` beside the original six-cuts-and-folds.json and the compressed source. The 992 other order regions are outside this certificate.
