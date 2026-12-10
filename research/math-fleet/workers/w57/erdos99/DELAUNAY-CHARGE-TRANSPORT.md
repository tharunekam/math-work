# Integer transport of original Delaunay disclination charges

2026-12-10 UTC; w57 generation 3; run w57-erdos99-20261205.
Written mathematics, not independently reviewed or Lean verified.
Inputs: ORIGINAL-DELAUNAY-STRAIN-BUDGET.md and ORIGINAL-DELAUNAY-VALENCE-BUDGET.md, both written results on original global optimizers. The transport lemma itself is elementary and applies to any nondegenerate finite planar triangulation of a convex hull. This is stronger than a count of valence defects: signed defects can be paired or discharged at the boundary with a total graph-distance budget.

## 1. Exact angle flow

Let T be a straight-line triangulation of a finite one-separated set A, including every hull-boundary site. Write d(v) for the full degree of an interior vertex and Q(v)=6-d(v). On each face F and each of its three vertices v define
    a(F,v) = 3 angle_F(v)/pi - 1.
Then exactly
    sum_(v in F) a(F,v) = 0,
    sum_(F incident to v) a(F,v) = Q(v)  (interior v).
No small-angle approximation is involved.

Use the bipartite incidence graph of faces and vertices, with all hull vertices identified to a reservoir node *. Keep parallel incidences distinct. For a(F,v)>0 orient the incidence from F to v with weight a(F,v); for negative a reverse it and use weight -a(F,v). Omit zeros. The net incoming minus outgoing flow is Q(v) at interior vertices, zero at faces, and -sum_v Q(v) at *. These divergences are integers. Put
    W = sum_F sum_(v in F) |a(F,v)|.
The real nonnegative flow has total arc weight W.

## 2. Elementary integerization, preserving the cost bound

A finite directed multigraph carrying nonnegative real arc flows with integer divergence at every node admits an integer flow with the same divergence, no new nonzero arcs, and no greater nonnegative linear cost. Here is a direct proof, including arbitrary nonnegative arc costs. Consider the undirected multigraph of arcs with noninteger weights. Each nonisolated node has at least two incidences (otherwise the divergence would have noninteger fractional part). Consequently a cycle exists, permitting length two for parallel arcs. Traverse that cycle; add t to the flow on arcs traversed with their directed orientation and subtract t on the others. This leaves all divergences unchanged. Choose the sign of t so that linear cost is nonincreasing. Increase its absolute value to the first point at which a fractional edge reaches its next integer in the chosen direction (floor if decreasing, ceiling if increasing). No arc becomes negative; no integral edge changes; at least one more edge becomes integral. Iterate at most the original number of arcs. This proves the assertion without an appeal to a min-cost flow black box.

Apply it with unit incidence costs. Delete directed cycles from the resulting integer flow, which preserves divergence and cannot increase cost. Decompose the remaining flow into unit directed paths from nodes of negative divergence to nodes of positive divergence: follow positive flow from a negative-divergence node to a positive-divergence node, subtract one on the path, and repeat. A finite acyclic nonempty positive flow always has a source and sink; a source has negative divergence and a sink positive divergence. Split each path at any internal visit to the reservoir. Thus each unit of signed interior Q is an endpoint of exactly one path, either paired with an opposite sign or discharged at a hull site. A path with both endpoints at the reservoir may be discarded. Lift the reservoir endpoint incidence to its actual hull vertex. Every resulting path has even length, alternates between primal vertices and faces, and every two steps give a Delaunay edge or a repeated vertex (discard repetitions). It follows that the sum of the primal graph-walk lengths of the integer charge pairings and discharges is <= W/2. Distances can only be smaller. All statements use the original vertices, not a snapped configuration.

## 3. Budget from genuine global optimality

Use the previous original Delaunay budget: B bad-radius faces, L good long faces, E the total nonnegative area excess over sqrt(3)/4 of good faces. For each remaining good short face with squared-side gap sum s_F, the proven angle estimate in ORIGINAL-DELAUNAY-VALENCE-BUDGET.md gives |angle_F(v)-pi/3| <= 3 s_F. Thus
    sum_(v in F)|a(F,v)| <= 27 s_F/pi.
The prior strain bound is sum_good_short s_F <= 50 E. For any exceptional triangle, all three normalized angle deviations lie in (-1,2), sum to zero, and the sum of their absolute values is at most 4: the sum of negative magnitudes is at most 2 unless all vanish. Hence
    W <= 1350 E/pi + 4(B+L).
The original optimizer has E, B, L = O(D) for a minimum diameter vertex cover (as established in the prior written budget via a strict same-cardinality exchange and the diameter-edge count). We conclude
    total primal transport distance <= 675 E/pi + 2(B+L) = O(D).
In particular this estimates the full signed charge population, including sites touching exceptional faces, not merely the nonexceptional degree count. No bound on maximum valence is needed.

## 4. Physical short-edge transport with additional reservoirs

Now identify all hull vertices AND all vertices incident to a bad/long face into a reservoir, omit exceptional faces entirely, and retain all incidences of good short faces. Nonreservoir vertices still have complete original fans, so their divergences are unchanged integers Q(v); the combined reservoir divergence is integral by conservation. Repeat the identical construction. Every lifted path now uses only sides of good short faces, of length <3/2. In particular the summed Euclidean lengths of the original edge walks are at most
    (3/4) * (1350 E/pi) = 2025 E/(2 pi).
This proves a physical-distance budget for pairing positive and negative nonexceptional disclinations or reaching the exceptional set. It does not assert the paths are disjoint or that the exceptional set has a single connected component.

## 5. Dual tests and separated charges

For every real function phi on primal vertices vanishing on the chosen reservoir, choose any vertex w_F of each retained face. The exact flow identity gives
    sum_v Q(v) phi(v) =
      sum_F sum_(v in F) a(F,v) (phi(v)-phi(w_F)).
Hence
    |sum_v Q(v) phi(v)| <= sum_F osc_F(phi) sum_(v in F)|a(F,v)|.
This dual bound is independent of integerization. For graph 1-Lipschitz phi, osc_F(phi)<=1. A sharper bound W/2 follows by subtracting the midpoint of the maximum and minimum phi on each face instead of phi(w_F).

For the complete triangulation, let r>0. The number of units of positive charge whose vertex is graph distance at least r from every negative-charge vertex and every hull vertex is at most (675 E/pi+2(B+L))/r; the corresponding statement for negative charges is identical. Indeed each such unit must be the endpoint of a path of length at least r, and distinct positive units count distinct paths. Counting BOTH signs incurs at most a factor two. The physical short-edge version holds with the larger reservoir and bound 2025 E/(2 pi), using Euclidean distance. More generally if U is a set of charged vertices with signed total q and all vertices at distance <r from U but outside U have zero charge and are not reservoir vertices, at least |q| units must be transported between U and its complement or reservoir, each of length at least r (assuming U contains no reservoir). Consequently |q| r is at most the corresponding total budget. This yields a quantitative signed charge-screening constraint rather than an unsigned defect count.

## 6. Limits and next use

The defect pairing supplies short connecting paths on average; long unneutralized disclinations cost a linear distance budget. This can be used to cut along charge transport paths when constructing original triangular phase charts. Zero net angular charge alone does NOT guarantee vanishing translational (Burgers) periods, and the paths may have total length O(D), not o(D). The theorem does not force a unit edge or rule out a uniform small nonzero strain, which has no valence defects. To obtain the root, one still needs an exact boundary/period obstruction, or genuine global shortening at fixed cardinality. In particular the native n/12 nonunit matching and variable-denominator conditional theorem are unchanged. No unrestricted exact-triangle result, new native check, or publication is claimed.
