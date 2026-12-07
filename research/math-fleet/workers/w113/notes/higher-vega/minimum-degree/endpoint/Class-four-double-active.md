# An explicit half in the double-active nine-type class-4 graph

Suppose the class-4 graph has exactly the nine [required types](Class-four-forced-six.md). Its central type is $S=2369$. Its two opposite pairs are $P=(30,1696)$ and $Q=(172,1554)$. If each opposite pair contains an actual edge and the physical weight of $S$ is at least $38/125$, the graph has a half with unordered energy at most $1/50$. The bound is strict when the physical central mass is larger.

For the calculation, multiply all masses by three, so the total weight is three and the minimum degree is one. Write $c$ for the resulting mass of $S$. The twelve landmark equations show that the two $P$ classes have equal mass $a$, the two $Q$ classes equal mass $b$, and all four other corner classes $D$ have mass $d$. They give $a+b=(1+c)/2$ and $d=(1-c)/2$. The rational checker recovers these identities directly from the twelve rows and verifies that their solution has two free coordinates.

Each $P$ vertex can see only the opposite $P$ side, $S$ and two corners of combined mass $2d=1-c$. It must see mass at least $c$ in the first two of those sets. For any edge joining the $P$ sides, the two endpoint neighborhoods in $S$ are disjoint, so their two opposite-side degrees sum to at least $c$. Each nonisolated $P$ vertex therefore sees at least $c-a$ of its opposite side. Since an edge exists, $2a\ge c$, and each side has at most $2a-c$ mass of isolated vertices. The same gives $2b\ge c$ for $Q$, whence $M=\max(a,b)\le1/2$.

For each $z\in S$, at least one of its $P$-neighborhoods has mass at most $2a-c$. If one side contains no nonisolated neighbor, use that side. Otherwise choose a nonisolated neighbor on one side; all its opposite-side neighbors, of mass at least $c-a$, are unavailable to $z$. Likewise choose a $Q$ side where the neighborhood has mass at most $2b-c$. Assign $z$ to this pair of selected sides, breaking ties arbitrarily. Its total neighborhood in those two sides is at most
$$
 (2a-c)+(2b-c)=1-c=2d.
$$
Each corner is nonadjacent to exactly one pair of sides; assign it to that pair. The four assignments are distinct among the corners. Apart from corner edges connecting opposite pairs of signs, there are no possible edges among any of the classified vertices: $S$ itself is independent and has no corner neighbors.

The four categories have total mass $c+4d=2-c$. Choose one of largest mass, and include the full $P$ and $Q$ sides corresponding to its signs. Their union is independent since all $P$ types intersect all $Q$ types. To attain a half, an additional $R=(2-c)/2$ is needed. Take as much as possible from the largest category, including all of its zero-cost corner of mass $d$, and fill any remainder using the two adjacent categories. This is possible because the category opposite the largest has mass at most $R$. The three used categories induce no edges.

At most $R-(2-c)/4=(2-c)/4$ selected mass comes from adjacent categories. In each such category only one sign differs, adding at most $M$ to the applicable neighborhood bound. The selected central mass is at most $R-d=1/2$ since its chosen corner is included. The physical edge cost, in the scaled units, is therefore at most
$$
 M(2-c)/4+2d(R-d)\le (2-c)/8+(1-c)/2 .
$$
At $c=114/125$ this is $9/50$, and the expression decreases thereafter. Dividing by nine gives the claimed physical bound. In ordinary graphs round by pairwise mass transfer as in the other class-4 half proofs. [Exact corner table and rational check](class4-double-active.json)
