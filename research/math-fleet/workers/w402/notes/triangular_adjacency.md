# Constructing the graph matrix from its triangular edge mask

For each vertex v, the lower triangular row consists of the v edge bits immediately following position v(v−1)/2−1. One shift places this directly in matrix row v. A multiplication and a mask place the reflected neighbors in column v.

Write r for the row, with r < 2²¹. Multiplying by the sum of 2^(21j) for 0 ≤ j ≤ 20 produces copies of r in disjoint 21-bit fields. The bit at 22k in that product comes from the unique equation i+21j=22k with 0 ≤ i,j,k ≤ 20. Reduction modulo 21 gives i=k, then j=k. Hence retaining positions 22k spreads the bits of r into the first column of the 22-bit lanes. Shifting left by v yields column v. Combining this with the lower row for every vertex gives precisely the symmetric adjacency matrix. Clearing successive low bits converts each row back to its ordered neighbor list.

The independent replay compares every resulting neighbor list, including its order, across all 71,134 certificate graphs. It covered 1,400,164 vertex rows, 1,648,322 present edges and 13,180,587 possible unordered edge positions. A second check uses all 1,540 single-edge graphs across orders 1 through 21 and each of the 21 complete graphs. The checked finite numbers are in `checker/bit-triangle.json`.

The Lean definitions and ground assertions are staged for pinned kernel verification. Their use in the full theorem requires a separate finite row replay.
