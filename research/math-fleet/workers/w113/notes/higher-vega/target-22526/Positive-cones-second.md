# Eight unrestricted maximum-independent-set strata and 25 further certified cone orbits

The first two positive packets together settle 66 of the 81 residual cone orbits and 124 of the 150 original physical cones on target 22526. Fifteen orbit representatives remain outside these packets. This second packet supplies 25 new orbits and was checked independently against the exact original signed regions. It verifies 3,208,549 polarized coefficients on 11,523 primitive cone rays. Together the two packets verify 4,475,990 coefficients. The largest one-region proof in the new packet has 1,019 rays.

The combination proves an unrestricted physical half of unordered energy ≤1/50 whenever at least one of the following eight independent sets attains the maximum weight, with all other coordinates arbitrary:

| Physical independent set | Previously surviving physical price cones now all resolved |
|---|---:|
| {1,7,9,12} | 10 |
| {8,10,12} | 1 |
| {1,2,3,14} | 10 |
| {2,3,4,14} | 14 |
| {3,4,5,14} | 4 |
| {4,5,6,14} | 14 |
| {5,6,7,14} | 10 |
| {1,7,9,14} | 11 |

When the maximum independent mass is at least 2/5, the previously registered graph-independent theorem applies directly. Below 2/5, a tie for a listed owner can be approached by weights for which that owner is unique, by adding a small uniform positive mass on its own vertices and normalizing. Every distinct maximal independent set misses at least one of those vertices. A smaller interior perturbation may make all physical site weights positive. Continuity of the minimum extends the statement to ties and zero coordinates.

The expanded physical palette takes any two disjoint independent sets I and J whose union has mass at least 1/2 at every ray of the region. This mass condition holds throughout their convex hull. Fill I completely and use the least expensive vertices of J to supply the rest. When I alone has mass greater than 1/2, an independent half is immediate; in the registered region every independent set has mass at most 2/5. A proper three-coloring of the remaining sites is unnecessary. The compact pair records reproduce each endpoint using its weighted load into I and increasing physical labels for ties.

Two complete regions additionally use diagonal dominance. For the normalized corner half s_i of a table let F_ij=25 times its ordered polarized physical cost averaged over the positive portfolio weights. The new check requires 1−F_ii≥Σ_{j:F_ij>1}(F_ij−1) at every corner. In the quadratic expansion any negative off-diagonal gap is absorbed by the two diagonal terms using 2xy≤x²+y²; nonnegative off-diagonal gaps help for nonnegative barycentric coefficients. The verifier uses unnormalized integer tables, multiplies away every distinct primitive denominator, and checks exactly the same inequalities. The two accepted regions together have 202 individually negative mixed gaps, including 187 in the 515-ray example. Their final half bounds still hold throughout both complete regions.

Run `node replay-positive-cones.mjs second` from this directory. For the price-cone generator and signed domain see ../capacity-price-cones. The reusable search and game entry points are described in Search-physical-portfolios.md.
