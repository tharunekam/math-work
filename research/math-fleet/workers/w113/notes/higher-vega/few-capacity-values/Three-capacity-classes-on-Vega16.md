# The original Vega graph with at most three capacity values

For the original sixteen-site Vega graph of index three, every probability weighting taking at most three values on the sixteen sites has a half of unordered edge mass at most **1/50**. All three capacities are arbitrary nonnegative real numbers. The classes can have any sizes. In a finite graph mapping to this graph, the same statement gives a set of floor(n/2) vertices spanning at most n²/50 edges when all sixteen fiber counts take at most three values. An unused fiber contributes a zero to the list.

There are 7,141,686 partitions of a sixteen-element set into three nonempty unlabeled classes. Equal class values include the cases with fewer than three values. The four physical automorphisms of the Vega graph reduce the calculation to 1,810,516 orbits. Together with the companion result for the Grötzsch maximal-signature graph, there are 2,529,534 individual orbits.

| Smallest class size | Vega orbits | Vega supplementary regions | Signature-graph orbits | Signature supplementary regions |
|---:|---:|---:|---:|---:|
| 1 | 67,799 | distinguished-site replay | 26,712 | distinguished-site replay |
| 2 | 249,235 | 1,974 | 98,694 | 474 |
| 3 | 548,031 | 1,806 | 217,658 | 1,169 |
| 4 | 690,726 | 2,862 | 274,614 | 1,464 |
| 5 | 254,725 | 1,437 | 101,340 | 515 |

Assign one variable to the per-site capacity in each class. On the side with maximum independent-set mass at most 2/5, the nonnegative variables and the weighted inequalities for each maximal independent set give a pointed cone of dimension at most three. Enumerate its primitive feasible ray generators by crossing pairs of independent row normals, including the coordinate boundaries. Normalize by total capacity. Each normalized point is in the convex hull of at most three resulting endpoints. The complementary independence range follows by Razborov's independent-set bound for triangle-free graphs, rational even blow-ups, and continuity. [Razborov, Theorem 3.6](https://doi.org/10.1070/SM9615)

The certificate interpolates physical admissible half vectors at the endpoints. For a portfolio at endpoint capacities of integer totals Sᵢ, let Yᵢₕ be the selected integer half in double-capacity coordinates for rule h. Then 0 ≤ Yᵢₕ ≤ 2vᵢ and its coordinate sum is Sᵢ. With positive integer rule weights wₕ of total W, the homogeneous quadratic gap has coefficients

$$Q_{ij}=4WS_iS_j-25\sum_h w_h Y_{ih}^{\mathsf{T}} A Y_{jh}.$$

Here A is the physical adjacency matrix. The expected unordered edge energy remains at most 1/50 when the corresponding matrix on the chosen rays is copositive. At least one actual interpolated half in the portfolio has this energy bound. An entrywise nonnegative matrix passes immediately. Otherwise the verifier checks its restrictions using both the division-free Schur test and independent simplex minimization. The extra certificates may pull a polygon into triangles, bisect a triangle, or specify physical box endpoints directly. All such endpoints satisfy the same coordinate and mass conditions. The reduced geometry and the complete replay allow ties and zero capacities.

The automorphism enumeration and a separate Burnside count agree in each of the ten host and class-size categories. The singleton case uses the prior distinguished-site theorem on every choice, including doubly marked partitions with two singleton classes. The other eight rows enumerate the unlabeled partitions directly. The files with suffix `-actual.json` are the outputs of the stock Node runs. Run `node verify-all-three-size.mjs vega` or `node verify-all-three-size.mjs marks` to repeat either graph. The source and independent Lean proof of the ternary criterion are in this directory.
