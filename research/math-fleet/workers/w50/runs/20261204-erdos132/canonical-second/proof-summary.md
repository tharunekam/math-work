# Diameter and second-largest distance multiplicity

The target is `OMA.R_erdos_132_R2_H1_R1.H1`. For a positive distance (d) in a finite planar configuration (S), if at most one realized distance exceeds (d), the number of unordered pairs at distance (d) is at most (3|S|/2). The classical result is due to Katalin Vesztergombi, *On large distances in planar sets*, Discrete Mathematics 67 (1987), 191–198. [Article](https://doi.org/10.1016/0012-365X(87)90027-6)

## Proof implemented in the candidate

Join two points whenever their distance equals (d). Deleting a vertex of degree at most one removes at most one edge. Deleting two adjacent degree-two vertices removes at most three edges. Induction therefore reduces the proof to an induced subgraph of minimum degree at least two. If all distances are at most (d), the existing canonical diameter estimate suffices. In the remaining case, write (D) for the unique distance greater than (d).

A non-extreme site and each of its neighbors constrain which other sites can be at distance (D). Three neighbors of a non-extreme site force a degree-one site. The proof separates possibilities according to which of the three mutual neighbor distances are (D). Thus every non-extreme site in the reduced graph has degree at most two.

At an extreme site (u), strict separation from the hull of the other sites places every incident ray in one open halfplane. A slope coordinate orders the rays and determines the signs of their pairwise determinants. A second geometric ingredient bounds the number of solutions to (|uw|=d), (|aw|=D) for a fixed site (a) with (|ua|≤ d). If two such points existed, the perpendicular bisector and the two distance bounds would put (u) in the triangle formed by (a) and those two points.

For five ordered rays, a second neighbor of the middle point would force two same-side flanks to be diametrical to one site. The preceding geometric bound excludes this when the other center is within distance (d) of (u). A determinant calculation excludes it when their distance is (D). The middle point would have degree one, so the reduced graph has maximum degree four. With four rays, each of the two middle sites has degree at most two. Strict chord ordering on their common circle provides the short distance needed in the two-circle argument. The minimum-degree hypothesis makes both degrees exactly two.

Finally, count incidences between degree-four and degree-two sites. Each degree-four site supplies at least two incidences, and each degree-two site receives at most two. Hence the number of degree-four sites is at most the number of degree-two sites. Summing degrees gives at most (3|S|) oriented edges. The canonical `pairMultiplicity` definition divides this count by two.

## Verification

The current W50 state and the receipts in this run directory identify the exact checked files and their verification scope. The artifact for the full canonical checker supplies the final type and axiom verdict. Use that verdict and its matching Git blob when filing.
