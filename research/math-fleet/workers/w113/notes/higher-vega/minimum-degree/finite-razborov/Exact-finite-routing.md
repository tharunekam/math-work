# Exact finite routing for the non-three-colorable branch

## Closed Jin threshold

Let G be triangle-free on n>0 vertices. Suppose G is not three-colorable and every degree is at least 10n/29. There is a set of floor(n/2) actual vertices whose induced graph has at most 15n²/841 edges. On the equality blow-up with n=29s the exact minimum is 12s²+6s floor(s/2). Since 15/841<1/50, this gives the sparse-half conclusion directly at the closed threshold.

Take a maximal triangle-free completion H. Degrees can only increase and H remains non-three-colorable. The original canonical reduction obtains eleven marks in H satisfying the edges of the Grötzsch graph from its Proposition 3.7 and Lemma 3.1. These uses require strict minimum degree above n/3, which follows here. Number the cycle vertices 0 to 4, their shadows 5 to 9 and the apex 10. Assign weights (3,3,3,3,3,2,2,2,2,2,4). The open neighborhoods in this order have masks (594,165,330,660,297,1042,1029,1034,1044,1033,992). Distinctness of marks is not required as a hypothesis. Häggkvist's classical weighted 29-vertex example and Jin's above-threshold structural theorem motivate this choice. [Jin, Triangle-Free Graphs with High Minimal Degrees](https://doi.org/10.1017/S0963548300000845)

Each vertex sees an independent pattern on the marks. Its weight is at most 10. Summing the scores by columns gives the sum of the eleven weighted marked degrees, which is at least 10n. Hence each vertex has score exactly 10, and all eleven marked degrees equal 10n/29. The eleven maximum-score patterns are precisely the eleven open neighborhoods. Two such patterns are disjoint exactly when the corresponding types are adjacent. Thus every physical edge respects the template.

Write m for the vector of type cardinalities, A for the adjacency matrix and w for the weights. Then 29 A m=10n 1. The exact integer certificate C satisfies C A=10 I and C 1=w. It gives 29m=nw. In particular n=29s since m₀−m₅=n/29. The candidate neighbors of a vertex of any type have total size 10s. Every degree is at least 10s, so all candidate edges are present. For the original graph, deleting any edge of this regular completion would violate its own minimum degree. This also characterizes the closed-threshold non-three-colorable graphs.

Take every vertex of types 0,3,5,6,7,8, and floor(s/2) vertices of type 9. The full types have 14s vertices and 12s² edges. Only types 0 and 3 can meet the pivot class, adding 6s edges per selected vertex. This proves the cardinality, the parity term and the constant 15/841.

For sharpness, normalize type capacities to w. At fixed selected mass one may minimize at a full/empty endpoint with at most one partial type. Varying two nonintegral coordinates oppositely gives a concave quadratic because the only quadratic coefficient is minus their nonnegative adjacency, so one endpoint does no worse. Each of the eleven pivots and 1,024 potential full sets gives a cost affine in the target mass on an interval with integer endpoints. Exact enumeration gives minima 12 and 15 at masses 14 and 29/2. Any policy feasible in the open interval is feasible at both ends. Its cost there is bounded below by their affine interpolation. The displayed selector attains that interpolation. Taking mass floor(29s/2)/s proves the actual discrete optimum for every positive integer s.

If n+29(n mod 3)≤87, the integer inequality 3d>n implies 29d≥10n. Hence this endpoint removes the full non-three-colorable canonical branch for every n through 29, every n≡1 mod 3 through 58, and every n≡0 mod 3 through 87.

## Direct neighborhood of the threshold

The following calculation allows the same physical selector to survive a genuine degree shortfall. For the marked maximal completion, let δ be its minimum degree and e=10n−29δ. The original Jin weighted average guarantees e≥0. Let D be the sum of the individual row deficits d(r)=10−w(r). Write h_j=29 deg(mark j)−(10n−e)≥0. The exact identity is Σ w_j h_j=29(e−D). Discard the non-tight rows temporarily and write m for counts of the eleven good types. For each bad vertex x let r(x) be its actual independent row. Then

    10 (29 m − n w) = C h − e w − 29 Σ_bad C r(x).

Let F={0,3,5,6,7,8,9}. For each subset U of F put W=Σ_{i∈U} w_i and a_j=Σ_{i∈U} C_{ij}. All eleven possible marked surpluses and 92 bad independent row patterns satisfy

    W w_j − 29 a_j ≤ 650 w_j
    W d(r) + 29 Σ_{j∈r} a_j ≤ 650 d(r).

The exact integer runner checks 13,312 inequalities, including the zero case for each subset. Equality in the second inequality occurs for U={0,3,5,6,7} and r=834 of deficit one. Substitute the identity for e and sum the two inequalities with nonnegative multipliers h_j/(29) and one per bad vertex. The result is Σ_{i∈U}(n w_i−29m_i)≤65e. Choosing U as the positive-deficit types bounds the total shortage on F by 65e/29 vertices in normalized mass units.

Start with the ideal half on the good classes, clipped at their actual capacities. For the pivot use the smaller of its capacity and n/58. Its shortage is bounded by the shortage relative to its full ideal capacity 2n/29. The clipped half loses at most M=65e/29 mass and has at most 15n²/841 unordered edge weight. Restore the lost mass from any spare physical capacity. Throughout the restoration the total selected mass is at most n/2, so the incremental unordered cost is at most nM/2. The same two-coordinate concavity argument on physical vertices gives an integral floor(n/2)-set, deleting fractional mass if n is odd. Thus, for η=10/29−δ/n,

    minimum half density ≤ 15/841 + (65/2) η.

This proves the sparse-half bound whenever δ/n≥36243/105125, including for the original graph contained in the completion. The rational error constant is sharp for the displayed local deficit inequalities; it is not asserted optimal for physical near-threshold graphs.

## Independence routing at arbitrary target size

For a triangle-free finite graph, let A be the independence number and assume 2k≤n. Some physical k-set S satisfies 2e(S)≤A(k−A), with truncated subtraction when A≥k. More generally, an explicitly exhibited independent set of size m suffices in the same bound when 2m≥k, since (A−m)(A+m−k)≥0. This yields the parity-sensitive necessary condition 2(floor(n²/50)+1)≤d(floor(n/2)−d) at every vertex of a strict one-third counterexample. The highest old admissible degree floor((2n−1)/5) is excluded when n≡1,3,9 mod 10. At n=29 the necessary shape is 10-regular with independence number 10.

The maximum-set proof exposes the general content of 246 lines of the existing five_mul_indep_lt_two_mul_card argument, preserving the original combinatorial core verbatim. The imported argument partitions the complement of a maximum independent set by degree into it, applies two exact finite averages and cancels the resulting integer inequalities. The previous stock application specialized k=floor(n/2) and assumed the 2n/5 obstruction to contradict a half with more than n²/50 edges. The source here separates those uses and includes the independent-subset case. [Razborov, More about sparse halves in triangle-free graphs](https://doi.org/10.1070/SM9615)

## Reproduction and verification state

The imported OMA Git blob for the independence result is 8cef00d238dafc476e6d451a3b4e9a72dc8e6344. The imported original marking reduction has blob 0ee3d707e4c2a7ee8e78439c15d9b2b0d997bc13. The W113 files provide the exact original-graph statements and contain no new axiom declarations. This checkpoint includes verified finite arithmetic and source-level Lean. A native exit and axiom report for these new Lean modules are pending.

Run `node verified-finite.mjs` and `node verified-jin.mjs` to regenerate the JSON reports. The first independently checks 2,494,024 named-independent-set inequalities and physical examples, including all 17,640 eight-vertex labeled triangle-free graphs with independence number at most three. The second checks all 2,048 profiles, the adjacency and inverse identities, 11,264 possible endpoint policies at each of two target masses, and every robust deficit bound.

The native order is FiniteRazborov separately, GrotzschPatterns before GrotzschMarking and GrotzschTightRows, then GrotzschPhysical, and GrotzschCutCensus independently with stock Lean. The source proof of the quantitative positive-shortfall interval and sharp all-s lower bound is the argument above with the exact numerical tables. The physical Lean conclusion proves the closed-threshold upper bound.
