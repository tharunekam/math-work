# A uniform strict gap for the degree-one-third Vega polytopes

For every index i≥3 and either choice of the two allowed Vega deletions, suppose w has nonnegative entries, total one, and every original host neighborhood has w-mass at least 1/3. There is a fractional half y with 0≤y≤w, total 1/2, and unordered edge mass at most **27146347/1358954496**, approximately 0.0199759058010. This improves the previous 359977/18000000 and gives a strict gap larger than 1/42000 below 1/50.

At index three the stronger 25061/1260000 was checked from both the signed inverse and the original degree constraints at 5e7d008e065c283f24fc184ca86ce801d83a7237. For all i≥4 the new witness replaces the single common distribution of physical group priorities at each deletion pattern by a distribution depending on the integer index or its projective interval. There is no cross-index weighting to interpolate. A convex combination of capacity vertices at a fixed index uses one distribution throughout its own polytope.

| Deletion indicators (apex, core) | Index ranges | Symmetric controls | Maximum unordered bound |
|---|---:|---:|---:|
| (0,0) | 25 | 76,026 | 106431697/5335154688 |
| (0,1) | 22 | 41,406 | 27146347/1358954496 |
| (1,0) | 25 | 52,881 | 230433821/11551113216 |
| (1,1) | 25 | 41,058 | 6777721/339738624 |

The input domain, signed inverse, sparse donor ray classes, literal vertex adjacency and group-count polynomial proof are those of 20ef17edf0ba777540de66e6d88a52519a72df53 and 2598e7666bff2870fc31b69d0a98206408649a77. At each original corner and for each order in the packet, completely fill the designated groups until one is partially filled in equal proportion across its vertices. Each selected vector respects all physical capacities and has mass 1/2. At a convex combination of corners interpolate the vectors with the same order. Unordered energy of the mixture expands into polarization controls for pairs of corners. The certificate bounds their nonnegative average, yielding at least one physical half of no greater cost.

For 4≤i<20 every pair of literal degree-polytope vertices is included. For i≥20 the original exact donor comparison retains all exceptional labels and compares the ordinary donors at the trackable offsets. The group fractions along each interval are clipped fractional-linear maps; their coordinatewise extrema occur at its endpoints, with the genuine limit used at infinity. Group edge numerators and total masses are homogeneous quadratics. Verifying the left square, left-right polarization and right square of the difference bounds that quadratic throughout the interval. Four different final intervals extend to infinity. The weighted group fractions use upward dyadic rounding, with an independently bounded integer-overflow margin. The new (1,0) partition puts one extra endpoint at i=148.

Run `python verify_segmented.py segmented-priorities-v1.json` next to the original minimum-degree verifier in the parent directory. Its complete machine-readable output is segmented-arithmetic-v1.json. The program uses integer arrays for every arithmetic test and exact fractions for bound extraction. Numerical linear programming was used only to find the integer priority weights.

## A consequence slightly below one third

Let k=9i−6−μ−ν for the selected original host, and let q be its normalized regular weighting. Every row sees q-mass k/(3k−1)=1/3+1/[3(3k−1)]. If Aw≥1/3−ε in every row, put a=ε/(ε+1/[3(3k−1)]). The combination w'=(1−a)w+a q satisfies the closed one-third neighborhood condition. A half y of w' loses at most a total mass when clipped coordinatewise to w, because positive excess of w' over w is at most a. Refill the clipped mass d≤a anywhere in the remaining capacities of w. The increase in unordered edge cost from the refill is at most d(1/2−d)+d²/2≤d/2; clipping itself cannot increase energy. Consequently E(w)≤27146347/1358954496+a/2.

In particular ε≤1/[62997(3k−1)] gives a≤1/21000 and hence E(w)<1/50. This is a statement about normalized weights on the specified weighted host with its row conditions. The structural classification of arbitrary graphs at smaller minimum degree is not needed for this deduction.
