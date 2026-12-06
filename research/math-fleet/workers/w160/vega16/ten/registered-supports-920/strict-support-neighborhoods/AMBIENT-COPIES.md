# Scaled copies of the full capacity polytope

For each of the 5,794 strict-support centers c, every point of (19c + P)/20 admits a balanced cut with combined ordered energy strictly below 2/25. Here P is the entire original 15-dimensional closed capacity polytope. For the 76 Grötzsch-only centers, the larger copy (22c + 3P)/25 has the same property. The endpoint may use all sixteen graph vertices, including coordinates absent from c. Smaller nonnegative scales follow from convexity.

The construction combines two choices of endpoint cut with the interpolation argument in INTERIOR-COPIES.md. Let A be the symmetric adjacency matrix, B(x,y) = xᵀAy, Q(x) = B(x,x), and let h be the stored half at c. Write q = Q(h) + Q(c−h).

1. At a point v of P, take v/2 on each side. Independent vertex neighborhoods give B(c,v) ≤ 2/5 and Q(v) ≤ 2/5. The mixed cost equals B(c,v)/2 and the endpoint cost equals Q(v)/2. At scale t, the resulting paired energy is at most (1−t)²q + (2/5)t(1−t) + t²/5. This establishes the 1/20 claim for 5,498 centers.
2. For the other 296 centers, and for all 76 centers at scale 3/25, use the greedy half of each of the 19,688 original vertices of P in the order prescribed by A(2h−c). The verifier finds the largest mixed cost M over all those vertices. Convexly interpolating the vertex halves gives a feasible half at any v in P with mixed cost at most M. The endpoint paired cost is at most Q(v) ≤ 2/5. It therefore suffices that (1−t)²q + 2t(1−t)M + (2/5)t² < 2/25.

The native graph contains 41 unordered edges. For an integer center w/T and center halves h/(2T), k/(2T), put Q₀ = Σ(hᵢhⱼ + kᵢkⱼ) over these edges. At a vertex y/V let x/(2V) denote its selected half and put M₀ = (Ah)ᵀx + (Ak)ᵀ(2y−x). Then q = Q₀/(2T²) and the mixed cost equals M₀/(4TV). The second strict comparison at a/b has integer numerator

$$
4b^2T^2V-25(b-a)^2 Q_0V-25a(b-a)M_0T-20a^2T^2V.
$$

The denominator is 50b²T²V. The checker compares the mixed fractions exactly, checks that every integer product computed as a JavaScript number remains exactly representable, and evaluates each final threshold with arbitrary-precision integers. It performed 7,323,936 greedy center–vertex comparisons. The smallest margins delivered by these choices were 367/26010000 at scale 1/20 and 4589206/10634765625 at scale 3/25.

The centers, policy data, Vega16 polytope and extreme-half rounding credits are documented in README.md. The strict-support face result and proof of the greedy construction are in INTERIOR-COPIES.md. Run `node verify-ambient-copies.mjs` in this directory to reproduce ambient-copies-receipt.json.
