# A sharp inequality for intersections of two random graphs on four vertices

Let G and H be independent draws from any distribution on the 64 simple labelled graphs on four vertices. For a graph K write e(K) for its edge count and τ(K) for its minimum vertex-cover size. The finite certificate proves

    (E e(G))² ≤ 14 E τ(G ∩ H).

The coefficient 14 is attained. Give a three-edge star, a disjoint two-edge star on the remaining three vertices, and the last edge respective masses 3/6, 2/6 and 1/6. In the bit encoding below their masks are 11, 20 and 32. Each has vertex-cover size one and intersections between different masks are empty.

## Matrix and reduction

For masks g,h let M[g,h] = 14 τ(g ∩ h) − e(g)e(h). The desired inequality is equivalent to xᵀMx ≥ 0 whenever all 64 coordinates of x are nonnegative. The row and column for mask zero vanish. All other diagonal entries are positive. Graph bit positions zero through five label the unordered pairs 01, 02, 12, 03, 13 and 23. A support is a separate 63-bit integer with bit g−1 indicating that nonempty graph mask g belongs to the support.

Suppose a negative vector exists, and among all such nonnegative vectors choose x with the fewest positive coordinates. Two distinct positive indices i,j with Mij > 0 must satisfy Mij² < Mii Mjj. Otherwise let d have entries d_i = Mij, d_j = −Mii and zero elsewhere. Then dᵀMd = Mii(Mii Mjj−Mij²) ≤ 0. If xᵀMd ≥ 0 move from x negatively along d until coordinate i vanishes. If xᵀMd < 0 move positively until j vanishes. The linear and quadratic terms in the change in xᵀMx are both nonpositive. The new vector contradicts the support choice.

This permits a coverage branch on any pivot g. A putative minimal support either omits g or is contained in g and its compatible neighbours. Each recorded coverage leaf lies inside a positive support. All 24 permutations of the four graph vertices preserve every entry of M, as checked entry by entry.

## Certifying a positive support

If a nonzero nonnegative vector y is supported in S and every entry of (My) restricted to S is nonnegative, it suffices to verify S without each j at which y_j > 0. For x supported on S choose t = min_{j:y_j>0} x_j/y_j. Then z = x − ty is nonnegative and supported on one of these proper faces. Thus xᵀMx = zᵀMz + 2t zᵀMy + t² yᵀMy ≥ 0. The empty face is the starting case. The generated directions have positive integer coefficients at most 24. Their validity is independent of the heuristic or simplex method used to find them.

## Independent replay

    node replay.cjs certificate.json.gz

The replay recomputes all 64 vertex-cover numbers from independent sets and uses BigInt when verifying dot products, determinant comparisons and the attaining example. It checks 53,638 positive supports and 100,607 positive direction terms. It then verifies all 45,380 listed cones through 1,967 representatives and 24 actual graph relabelings. A separate 91,165-node coverage graph reaches every possible minimally supported negative vector. The original producer can be run with

    node generate.cjs output.json.gz

The JSON has deterministic ordering. Gzip encoding may vary between compressors. The replay does not call the producer.

## Consequence for a tetrahedron-free three-graph

Fix a two-colouring. Let x denote the conditional density of triples with two draws of the first colour and one of the second, and y the opposite density. Draw four second-colour vertices independently with replacement. For a random first-colour vertex its link on the four labelled positions is a simple graph G. For two independently drawn first-colour vertices the positions yielding a three-edge with that pair form an independent set in G ∩ H. Therefore 4(1−x) ≥ E τ(G∩H). Conditional on the four draws the proved quadratic bound applies; its averaged numerator is at least the square (6y)² by Cauchy. We obtain x+(9/14)y² ≤ 1, and by reversal y+(9/14)x² ≤ 1.

For first- and second-colour vertex weights a,b with a+b=1, the fraction of all ordered triples that are crossing edges is 3ab(ax+by). The parabolic bounds give a maximum of at most (5√7−7)/12, about 0.51906305. To see the scalar transfer let c=9/14, let q be the positive root of q+cq²=1 and put k=2cq. The two tangent inequalities are x+ky ≤ q(1+k) and y+kx ≤ q(1+k). Assume a≥b. If b≥ka, combine them with nonnegative coefficients a−kb and b−ka to get ax+by≤q. Otherwise maximize a(1−cy²)+by to get a+b²/(4ca). The resulting crossing bound f(b)=3(1−b)²b+3b³/(4c) is increasing since f'(b) = 3(1−2b)² +(9/(4c)−3)b² ≥ 0. At b=k/(1+k) it is 3q b(1−b) ≤3q/4. Thus the same upper bound holds globally. The ordered alternating construction gives examples tending to 1/2. This determines neither the precise weakly two-colourable limit nor the unrestricted Turán density.

The exact replay and the generic Lean inference rules are separate milestones. The numeric JSON has not yet been reimported and audited by Lean.
