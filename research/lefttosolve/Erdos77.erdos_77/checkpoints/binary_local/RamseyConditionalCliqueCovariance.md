# Exact conditional covariance at every partial vertex coloring

Let F and H be families of cliques of opposite edge colors in a finite graph. Members of F need not have the same size, and the same applies to H. Fix an arbitrary partial binary vertex coloring P. The remaining vertices receive independent fair colors. Let X,Y count all cliques in the respective families that are monochromatic in their vertex colors. For each free vertex v define

    D_v X = [E(X | P,v=1) − E(X | P,v=0)] / 2

and similarly for Y. All expectations below condition on P. Then

    E(XY) − E(X) E(Y) = Σ_{v free} D_v X · D_v Y.

The identity holds more generally with arbitrary real-valued scores of the vertex colors within each individual clique. It uses linearity and the graph constraint that two cliques of opposite edge colors meet in at most one vertex. To prove it for a pair S,T, if their remaining free supports are disjoint their scores are independent and every product of derivatives vanishes. If they meet at the single free vertex v, the scores are independent after conditioning on v, while at any other free vertex one of their derivatives is zero. The covariance of their two conditional means on the fair bit v is exactly the product of the displayed half-differences. Sum over S,T. With independent probabilities p_v in place of fairness the contribution of coordinate v is p_v(1−p_v) times the product of the two full conditional differences.

For the actual monochromatic-clique indicators the identity is particularly inexpensive to evaluate. A clique containing pinned vertices of both colors contributes zero. If it contains pins of a single color, its mean is 2^(−m), where m is its number of free vertices. Each of those free vertices contributes +2^(−m) to its half-difference if the pin color is 1 and −2^(−m) if it is 0. A clique containing no pins and at least one free vertex has mean 2^(1−m) with all first differences zero. Thus the identity uses the original clique lists and one signed accumulator per free vertex. The two-pin signed codegree formula in RamseyTwoPinCliqueCovariance.md is its specialization with exactly two fixed vertices.

If every total coloring has both kinds of witness, the identity imposes the local constraints E(X)≥1, E(Y)≥1, and

    [E(X)−1][E(Y)−1]+Σ_v D_v X D_v Y ≥ 0

at every partial coloring. The last expression equals E[(X−1)(Y−1)]. If it is negative in a candidate graph, one can find a violating complete vertex coloring by repeatedly choosing a child with negative conditional expectation; the parent mean is the average of its two children. This gives a finite falsification procedure for the critical partition requirement. It does not turn satisfaction of the local constraints into a sufficient test for two-edge-color Ramsey criticality.

## Exhaustive calibration

For a partial assignment with d free coordinates, let M=2^d and let S_X,S_Y,S_XY denote unnormalized sums over its completions. If S_X⁺(v),S_X⁻(v) denote the two child sums, the verified integer identity in the program is

    M S_XY − S_X S_Y = Σ_v [S_X⁺(v)−S_X⁻(v)][S_Y⁺(v)−S_Y⁻(v)].

The enumerator checks all 243 partial colorings of the 5-cycle and all 1,594,323 partial colorings of the 13-vertex circulant with edge differences ±1,±5, using red edges and blue cliques of orders 2 and 3 respectively in the latter graph. Conditional covariances range from −1 to 1 on the 5-cycle and from −18 to 45 on the 13-vertex graph. Negative conditional covariance occurs at 70 and 945,282 assignments respectively. Both graphs satisfy all the local cover constraints; on the 13-vertex graph the smallest local E[(X−1)(Y−1)] is 90. Program arithmetic is exact at both sizes, with explicit guards bounding all counts and intermediate products within the available integer precision.

`RamseyActualConditional.lean` verifies the all-partial-assignment sum identity for the actual graph clique counts and proves that a negative certificate produces a completed coloring missing one family. `RamseyConditionalCovariance.lean` proves the integer-valued version for arbitrary scores depending only on the colors of their clique. The real-valued and unequal-bias statements above follow from the conditioning calculation. The graph-specific finite results leave the diagonal Ramsey-root limit open.
