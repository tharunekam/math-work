# Sparse halves on every triangle of extreme capacities in the fifteen minimal residual Vega supports

For each inclusion-minimal residual support \(S\) of the literal sixteen-site Vega graph, impose all independent-set inequalities \(w(I)\le2/5\), alongside \(w\ge0,\sum_{i\in S}w_i=1\). Write \(P_S\) for that polytope of physical capacities. Every convex combination of **any three extreme points** of \(P_S\), with arbitrary nonnegative real coefficients, admits a half of unordered energy at most \(1/50\) in the original graph. The three points need not span a face. Repetitions are allowed. The result passes to every graph mapping into the weighted host, by proportional pullback along occupied fibres, and to the usual sparse floor half for unweighted graphs, by concave two-coordinate rounding. This domain includes weights on every site of the indicated support. Other convex combinations in \(P_S\) require additional work.

The [residual support census](../Residual-fractional-colourings.md) and the original [physical isomorphism maps](../maximum-degree-policies.json) give four representatives of the fifteen masks. The rays here are extreme points of the independence polytope, including its non-pentagonal extreme capacities. Every segment between two rays has an affine physical selector without subdivision. Every triangle has either an affine physical selector or an exact midpoint subdivision of depth at most three carrying affine selectors on its pieces.

| Mask | Isomorphic minimal supports | Extreme capacities | All segments | All input triangles | Final closed triangles | Bisections |
|---:|---:|---:|---:|---:|---:|---:|
| 56286 | 3 | 156 | 12,090 | 620,620 | 620,672 | 52 |
| 22015 | 2 | 155 | 11,935 | 608,685 | 608,756 | 71 |
| 22526 | 4 | 263 | 34,453 | 2,997,411 | 2,999,007 | 1,596 |
| 24542 | 6 | 310 | 47,895 | 4,917,220 | 4,922,600 | 5,380 |
| Total over representatives | 15 | 884 | 106,373 | 9,143,936 | 9,151,035 | 7,099 |

## Exact verification

The [replay program](verify_capacity_triangles.mjs) reads the sixteen physical adjacency masks in the previously checked [original maximum-degree packet](../Maximum-degree-portfolios.md). It first clips the physical weight simplex by all maximal independent-set inequalities \(5w(I)\le2\). A newly cut segment is identified from its two vertices' common active constraint rows, using exact integer rank. Crossing rays are generated in homogeneous integer coordinates and reduced by their gcd. This is the normalized double-description construction explained in that packet.

At a rational vertex \(w_i=v_i/S\), with \(S=\sum v_i\), a candidate half \(y/(2S)\) is built by taking some sites fully and at most one site partly. Every candidate used satisfies \(0\le y_i\le2v_i\) and \(\sum y_i=S\). For two corners with respective sums \(S,T\), the mixed test on their choices \(y,z\) reads
\[
                      25y^\mathsf T A z\ \le\ 4ST .
\]
It includes a same-corner test. These are integer comparisons on the original edge relation. If the three diagonal tests and the three pair tests hold, use the barycentric interpolation of the three chosen halves. Its capacities and its total mass satisfy the required inequalities by linearity, and the quadratic energy is the convex combination of the nine polarized entries using the products of the barycentric coefficients. It is therefore at most \(1/50\) throughout the real triangle.

The search selects up to 24 actual halves per ray to test compatibility. The certificate uses exact arithmetic for the eligibility and energy of every chosen half, independent of the numerical scores used to prioritize candidates. Bit intersections certify **9,121,736** triangles immediately. For the remainder, the program uses the full eligible corner lists and a deterministic finite constraint search. If necessary it bisects an edge of a triangle at its exact rational midpoint; the two closed children exhaust the input triangle. A positive leaf recomputes all nine polarized inequalities on the chosen physical vectors. The [receipt](capacity-triangles.json) records the unabridged domain counts, depths and short-list checksums. Each real interpolation also works when a physical capacity or a barycentric coefficient vanishes.

The independent-mass study [on the original polytope](../Maximum-degree-portfolios.md) covers every capacity in its stated smaller cutoff regions. At independent mass at least \(2/5\) the general sparse-half conclusion follows from Razborov's Corollary 3.7 by rational approximation for finite positive weights. [Razborov, More about sparse halves in triangle-free graphs](https://doi.org/10.1070/SM9615). The present finite computation supplies physical selectors for the displayed domains at and below the independent-mass cutoff.
