# Physical angular quotients and regular polygon containment

Let B be a nonempty finite subset of a positive-radius circle, with h sites and s distinct positive chord lengths. Let X be the finite set obtained by translating the center to zero and reading each nonzero translated coordinate as a complex unit. The Lean declarations keep the original circle center and radius throughout.

* The ratio t=u/v of two translated sites has absolute value 1, and their physical distance is r·|t−1|. If two different unit ratios give the same chord, their product is 1 by ConcyclicChordProduct.chord_pair. A positive chord therefore occurs at at most two different directed angular quotients; the identity contributes one further quotient. Hence |X/X|≤2s+1.
* The earlier CircleMajority.quotientSubgroup result at the immutable dependency in modules.json shows that X/X forms a subgroup when 2|X/X|<3h. Writing N=|X/X|, Lagrange's theorem gives tᴺ=1 for t∈X/X. Because the complex units have exactly N solutions of that equation, equality of finite cardinalities yields X/X=μ_N.
* Choose v∈B. Every site differs from the center by its scale v times a root in μ_N. This gives a regular N-gon containing B at the original physical center and radius. Conversely every chord of this polygon has a nonidentity quotient in μ_N=X/X, so it is already realized in B. The exported theorem cover_with_full_spectrum includes this equality of physical spectra.
* If 4s+2<3h, the subgroup hypothesis follows immediately. In particular, with h=2m≥4 and s≤m, the containing polygon has 2m or 2m+1 vertices. B equals the former, or is obtained from the latter by deleting one vertex. The proof yields the complex rotation/scale and the point deleted.

The exact replay traverses all 8,388,583 normalized subsets with at least two sites in regular polygons of orders 3 through 23. Of these 640,182 satisfy the group threshold, 492,817 satisfy the physical distance threshold, and 190 are even extremizers on the stated range. Exactly 18 are full regular polygons and 172 are one-vertex deletions. The replay checks every inverse identification and every original chord of the recovered regular container.

The source uses the earlier W50 multiplicative subgroup proof and the earlier RegularRingCoordinates realization. Source manifests and the stock Lean grade are separate from this finite validation.
