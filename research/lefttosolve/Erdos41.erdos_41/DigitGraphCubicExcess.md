# Cubic excess in any two-coordinate B₃ encoding

Let E be a finite bipartite graph with u and v vertices on its two sides and e edges. Suppose each edge (x,y) represents a site x+y of an integer B₃ set and all e codes are distinct. Both alphabets are arbitrary. Then

    e ≤ u + v + (uv)^(2/3).

The same result applies to any injective encoding satisfying the additive cycle identities, in particular to the quotient/remainder digit graph of any finite B₃ row at any modulus.

Here is the sharper integer inequality behind the estimate. Repeatedly delete vertices of degree zero or one until the remaining graph is empty or has minimum degree at least two. Write U,V,F for the two resulting vertex counts and the number of edges. If the core is nonempty then

    F (F−U) (F−V) ≤ UV (UV−F).

The proof uses the three-edge path budget from DigitGraphGirth.md. For an edge xy write d_x and d_y for its endpoint degrees in the core, and pick the edge uniformly. The average of (d_x−1)(d_y−1) is at least the exponential of the average of log(d_x−1)+log(d_y−1). The latter two means are F⁻¹Σ_x d_x log(d_x−1) and F⁻¹Σ_y d_y log(d_y−1). The function z↦z log(z−1) is convex for z≥2; its second derivative is (z−2)/(z−1)². Jensen on each side now gives a lower bound (F/U−1)(F/V−1) for the original average. At most UV−F three-edge paths are possible, since their endpoints are nonadjacent and determine at most one path. Multiplying out yields the integer inequality. Equality really occurs, for example on the eight-cycle with U=V=4 and F=8.

Deleting a vertex of degree d≤1 changes edges minus vertices by 1−d≥0. Consequently the core excess F−U−V is at least the original excess w=e−u−v. If w>0 the core is nonempty. Each of F,F−U,F−V is then at least w, so w³≤(UV)²≤(uv)². If w≤0 the displayed result follows immediately. This removes the leading constant and the separate large-degree case in the elementary pruning-only estimate.

In particular, if a row has e≥c N^(1/3) sites through N in an injective integer-sum encoding whose two digit alphabets both have o(N^(1/3)) possible entries, then uv≥(c−o(1))^(3/2) N^(1/2). The ambient rectangle of all digit combinations must exceed the number of represented sites by a factor of order at least N^(1/6). This constrains any such digit factorization of a candidate with positive lower cubic density; no factorization hypothesis is imposed on the original conjecture.

The companion finite replay checks the cubic integer core inequality and the excess inequality on all B₃ digit graphs on four left and four right vertices identified independently by actual integer triple sums. The pure Lean sources DigitEdgeCode.lean, DigitEdgeLabels.lean and DigitEdgeTrades.lean separately formalize the all-order combinatorial transfer to ordered lists: integer B_h of the encoded site set, uniqueness of edge bags with given margins, and absence of disjoint nonempty equal-margin pairs of length at most h. The simple-cycle interpretation of these equivalent conditions uses the balanced directed graph argument in DigitGraphGirth.md.
