# An arithmetic obstruction for a family of four-cycle leave components

Suppose a simple C₄-free host contains a nonempty family of odd leave four-cycles. Assume each of their vertices has the same host degree D and exactly two neighbors outside the union of the family. Write p for the number of components, s for the number of exterior vertices, and q=D−3. As in the two-exterior analysis, the symmetric quotient adjacency A on these components is q-regular: a vertex has one neighbor along its internal matching and one neighbor in every adjacent component, where the cross block is a permutation.

If q≥585, then **q must be a perfect square**. No lower bound on the degrees of the exterior vertices is required.

For each component i let the row dᵢ count, at each exterior vertex, the number of its neighbors in i. Two coordinates equal two and four equal one. Thus ‖dᵢ‖²=12. Write B for the matrix with these rows. For i≠j the sixteen core pairs between i and j each have exactly one common neighbor. The intermediate vertex can be in one of the endpoint components, another family component, or the exterior. These three counts give

    16 = 8Aᵢⱼ + 4(A²)ᵢⱼ + (BBᵀ)ᵢⱼ.

The diagonal of A² equals q. The full matrix identity is therefore

    BBᵀ = 16J − 8A − 4A² + 4(q−1)I.

On the subspace perpendicular to the all-ones vector, BBᵀ equals 4(qI−(A+I)²). Every eigenvalue of A on that subspace consequently lies in [−1−√q,−1+√q]. Since rank B≤s, all but at most s of these eigenvalues are roots of (X+1)²−q. If q is a positive nonsquare integer, the two roots have the same algebraic multiplicity in the integer characteristic polynomial of A by irreducibility. The principal eigenvalue q is neither root. If t counts the remaining eigenvalues on the perpendicular subspace with multiplicity, then t≤s. Taking the trace, since A has a zero diagonal,

    0 ≤ q − (p−1−t) + t(−1+√q),
    p−q−1 ≤ t√q ≤ s√q.

The first relation is an upper bound on the exact trace 0, with no rounding of individual eigenvalues.

Each pair of adjacent components has at most two common quotient neighbors, and each nonadjacent pair has at most four, by the nonnegative off-diagonal overlap. Counting two-step walks out of one component, excluding returns, gives

    q(q−1) ≤ 2q + 4(p−1−q),  hence  q(q−3) ≤ 4(p−q−1).

The six-boundary/three-silent result gives s≤6(q+1)+3. For q≥3, squaring and cancelling a factor of q yields the necessary inequality

    q(q−3)² ≤ 16(6q+9)².

The difference of the left and right sides is q³−582q²−1719q−1296. At q=585+x this equals x³+1173x²+344016x+19764, strictly positive for x≥0. The obstruction follows. It holds for this specified family; other possible regular or irregular hosts in the Ramsey problem remain.

The structural per-pair count and exterior cap come from the accompanying two-exterior note. This argument uses the spectral theory of the component quotient. W103's earlier connectedness and expansion bounds concern the leave adjacency of the whole regular graph.
