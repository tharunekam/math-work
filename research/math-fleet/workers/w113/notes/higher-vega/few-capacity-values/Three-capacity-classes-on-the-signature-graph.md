# Arbitrary three-valued capacities on the sixteen maximal signatures

Let H be the disjointness graph on the sixteen maximal independent-set signatures of the Grötzsch graph. Partition all sixteen sites into at most three classes in any way. Assign an arbitrary nonnegative capacity per site to each class and normalize the total to one. There is a feasible half whose unordered edge mass is at most 1/50. For an n-vertex graph mapping into H this proves the floor-half edge bound whenever the sixteen fiber counts take at most three values, including zero among the values when there is an empty fiber.

There are 7,141,686 unordered partitions into three nonempty classes. One- and two-valued weights occur by assigning equal values to distinct classes. The physical graph's automorphisms give 719,018 orbits. The following counts group them by the number of sites in a smallest class.

| Smallest class | Orbits | Verification |
|---:|---:|---|
| 1 | 26,712 | Distinguished-singleton theorem on all its labeled choices |
| 2 | 98,694 | 98,220 single-policy regions and 474 supplementary certificates |
| 3 | 217,658 | 216,489 single-policy regions and 1,169 supplementary certificates |
| 4 | 274,614 | 273,150 single-policy regions and 1,464 supplementary certificates |
| 5 | 101,340 | 100,825 single-policy regions and 515 supplementary certificates |

For each partition the exact inequalities for all maximal independent sets, together with nonnegative class capacities, describe the cone with independence ratio at most 2/5. Normalization makes its nonempty section a compact polygon, segment or point. Cross products of pairs of independent active rows give all its extreme rays. When a maximal independent set has weight greater than 2/5, the weighted consequence of Razborov's sparse-half theorem applies. Rational even blow-ups and compactness give that consequence for real capacities. [Razborov, Theorem 3.6](https://doi.org/10.1070/SM9615)

The certificate constructs half vectors at the endpoints. For a lottery of rules, the same barycentric coefficients interpolate one half for each rule throughout a triangle, preserving every box bound and the half total. The ternary copositivity test proves the expected energy is at most 1/50, so at least one half in the lottery achieves it. A normalized point of a cone in three dimensions uses at most three rays. On exceptional polygons the checker successively uses a portfolio on the whole polygon, a fan from a vertex to all opposite edges, or a bisection of a triangle, according to the recorded certificate. The remaining terminal triangles encode their physical half vector at each endpoint.

The orbit calculation is made in two ways. One enumerates unlabeled three-part partitions and keeps a canonical representative under all physical automorphisms. The independent Burnside count enumerates each pair of a graph automorphism and a color permutation, propagates a color around every cycle, and counts surjective colorings by their smallest fiber size. The two totals agree in every row. The smallest-class-one family is covered by the separately replayed distinguished-site theorem, which can distinguish more than one singleton when a partition has several of them.

For finite graphs pull the admissible half vector back through the coloring. Its edge mass in the given graph is bounded by its mass in the complete fiber blow-up. Moving equal and opposite mass between two fractional coordinates gives a concave quadratic along the interval of feasible transfers, since the adjacency is nonnegative and diagonal-free. Taking an endpoint does not increase energy. Once at most one fractional vertex remains, rounding that last vertex down gives a floor half.

Run `node verify-all-three-size.mjs marks` in this directory. The program rebuilds all physical adjacencies, maximal independent sets, automorphisms, cone rays, physical halves, exact quadratic inequalities and both orbit counts. The binary and ternary inequalities with negative entries are checked by division-free Schur comparison and independent simplex minimization.
