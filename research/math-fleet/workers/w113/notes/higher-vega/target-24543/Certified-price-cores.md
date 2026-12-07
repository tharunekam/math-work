# A complete maximum-independent-set domain on the thirteen-site Vega core 24543

Let the original thirteen physical sites in support 24543 have arbitrary nonnegative capacities of total one. If the independent set on physical sites {8,10,12} has maximum mass among all independent sets, there is a physical half of unordered edge energy at most 1/50. This includes ties and boundary weights. Under the thirteen-site increasing physical order this owner is mask 2688.

The [decision forest](Price-forest.md) certifies the constructive price bound and all strict infeasibilities. It leaves exactly three exceptional systems for this owner, with eligible masks 96, 103 and 120, in the order 113, 114 and 115. There is no nonidentity graph automorphism. The [physical portfolios](certified-price-cores.json) cover all three closed regions.

| Forest index | Eligible mask | Proved regions | Corner occurrences | Unordered pairs including diagonals | Positive policy terms |
|---|---:|---:|---:|---:|---:|
| 113 | 96 | 1 | 268 | 36,046 | 7 |
| 114 | 103 | 14 | 4,167 | 668,970 | 79 |
| 115 | 120 | 13 | 5,535 | 1,223,325 | 76 |
| Total | | 28 | 9,970 | 1,928,341 | 162 |

Each normalized corner has an explicit physical half for every policy. At an interior capacity use the barycentric interpolation of that policy's corner halves. This preserves the individual site bounds and the half total. Expanding the mean cost over the positive portfolio gives a quadratic form in the nonnegative barycentric coordinates. The asserted bound holds at every polarized pair in every region, hence at least one feasible policy half attains it. In the two subdivided chambers the verifier reconstructs and covers every opposite facet of the original physical pull.

The independent-mass shortcut covers maximum independent mass at least 2/5. In the range below 2/5, any strictly positive weights tying this owner can be perturbed toward generic weights favoring it uniquely. For instance add a small strictly positive perturbation concentrated on its members, then a still smaller generic perturbation of all the coordinates. Every different maximal independent set omits at least one of the three members. After normalization the strict inequalities for the other formerly smaller owners persist. The same perturbation with all entries positive approximates zero coordinates as well. Compactness of the feasible half and continuity of its energy transfer the bound to the original capacity.

Run the [original-coordinate verifier](verify_certified_price_cores.mjs) in Node. It independently checks that the entire owner has been supplied, reconstructs the chamber geometry, reconstructs every actual endpoint half and reproduces the [integer arithmetic counts](certified-price-replay.json). The remaining nineteen maximum-independent-set domains require separate arguments.
