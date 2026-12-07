# A perturbation below 20/59 using only marked degrees

Every finite triangle-free graph on n vertices with minimum degree at least **46999056 n / 138647227** has floor(n/2) vertices spanning at most n²/50 edges. This threshold is exactly 20/59 − 4/138647227. A degree requirement on at most sixteen specified vertices suffices when the graph already contains an induced Grötzsch graph.

More precisely, fix eleven such marks and select one representative of each occupied weight-nine mark-neighborhood. Suppose every selected vertex and each mark have degree at least (20/59 − ε)n, where 0 ≤ ε ≤ 2/3835. All other degrees are unrestricted. Then the normalized unordered sparse-half energy is at most

    1999/100000 + ε / (2(4/2773 + ε)).

The five hard types have masks 417, 834, 676, 360 and 720. Since 20/59 − 2/3835 = 22/65, the [population inequalities](Hard-occupancy-degree-bounds.md) rule out four and five occupied types throughout the interval. In particular, the inequality for exactly four is 65d ≤ 22n − 3B with B the positive total size of those classes.

Write x for the probability masses of the 103 legal signatures. Each mark incidence is at least p=20/59−ε. For any chosen hard representative of signature h the mass of all disjoint signatures is at least p. The [local 20/59 certificate](Closed-twenty.md) uses the mark rows and the average of the disjoint-neighbor rows for its indicated compulsory hard signatures. The source rational matrices use only physical half selectors in every one of the six branches. The five remaining branches have the following [reserve probabilities](twenty-local-degree-reserves.json).

| Family up to pentagon symmetry | Minimum guaranteed mark incidence and required average hard incidence |
|---|---:|
| No hard signature | 10/29 |
| One | 11/32 |
| Adjacent pair | 12/35 |
| Opposite pair, with the intervening signature optional | 14/41 |
| Spread triple | 16/47 |

Each reserve r is supported on legal signatures allowed by the branch. Its eleven mark incidences and, when present, its required average hard incidence are all at least 20/59 + 4/2773. Let γ=4/2773 and t=ε/(γ+ε). The vector x'=(1−t)x+tr meets the closed 20/59 inequalities on every required row. It belongs to the same relaxed family. The original proof of the half-energy cap is an exact inequality on this entire capacity polytope; the artificial vector need not be the class distribution of a graph. It gives a half of x' of unordered disjointness energy at most 1999/100000.

The total variation between x and x' is at most t. Clip the selected half down to the x capacities and refill the lost mass in spare x-coordinates. The amount moved is at most this total variation. For any symmetric zero-one adjacency relation, including the permissive diagonal on the empty signature, the unordered quadratic energy of a half of total 1/2 increases by at most one half of the amount moved. Indeed, along the straight segment between the halves its gradient entries lie in [0,1/2]. Dotting with the signed displacement of total zero bounds the derivative by half its positive mass. The transferred half can be lifted proportionally to the original vertices. Signature disjointness upper-bounds actual graph edges. Two-coordinate endpoint rounding in the original loopless graph and the possible deletion of one half-vertex give the integer floor-half conclusion.

If ε ≤ γ/49999, then t ≤ 1/50000 and the cap is at most 1/50. For the global minimum-degree statement the threshold lies above 1/3. The published three-colorable case follows from Bedenknecht, Mota, Reiher and Schacht, Corollary 1.3(b). For the other cases use the maximal triangle-free supergraph and marked Grötzsch reduction of [the closed theorem](Closed-twenty.md); the edges of the original graph are a subset of the supergraph edges.

The [reserve checker](verify-twenty-local-degree-perturbation.mjs) reads the actual compressed Gram certificates, checks that no additional degree products occur, rebuilds legal signatures, tests each rational reserve and cutoff, and matches the [arithmetic receipt](twenty-local-degree-replay.json). The underlying 20/59 replay is `node verify-jin-twenty.mjs` and checks 8,678,432 polarized entries. The reserve and transfer argument is separate from that computation.
