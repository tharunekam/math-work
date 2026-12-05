# A unique optimal coordinate with density approaching one half and vacancy approaching one quarter

For every even (m\ge8), set (N=2^m). There is a square-free subgraph of (Q_{m+1}) whose last coordinate is the unique maximum-cardinality choice with all other edges fixed. Its counts are

| Quantity | Count |
| --- | --- |
| Retained last-coordinate edges | (N/2+2) of (N) |
| Empty faces incident to that coordinate | ((m-4)(N/8-1)) of (mN/2) |
| Total retained edges | ((m+1)N/2+N-2m+2) of ((m+1)N) |

In particular the graph has edge density above one half. No bound depending only on the surplus of a uniquely optimal coordinate can force its incident vacancy fraction to vanish with that surplus. This construction establishes uniqueness for one specified coordinate.

## Construction and uniqueness

Use the paired quadratic (q) on the first (m) coordinates from `paired_star_obstruction.md`, with even-indexed coordinates carrying linear coefficient zero. Write (H) for the graph retaining direction (i) at (x) when (q(x)\ne q(x+e_i)). It is (m/2)-regular and square-free. As proved in `paired_selector_gate.md`, its two connected components are the level sets of (q+\mathrm{parity}). Within either component (q) is a bipartition, with equal shore sizes by regularity.

Take the two sites (d_0=0) and (d_1=2^1+2^2+2^4), indexing coordinates from zero. Both have (q=0), lie in opposite components, and have Hamming distance three. Delete every edge of (H) incident to either site to obtain (K). In each of the two horizontal facets start with (K). For facet (t\in\{0,1\}) also add at each vertex the unique (H)-missing direction in pair (2t+q(x)), numbering pairs from zero. This is a perfect matching because (q) stays fixed along its added edge, and the two within-pair slopes are constant there. It preserves square-freeness even before the two deletions. On a face using distinct pairs the two holes of (H) are adjacent, and on a within-pair face the two parallel holes lie at different (q) values. The matching uses different pairs at these two values. The two facets' added matchings use disjoint directions, and both lie outside (H), so the intersection of the facets is exactly (K).

The independent sets of (K) give precisely the feasible last-coordinate rows. The unique maximum independent set of a connected regular bipartite graph after deleting one vertex is its undamaged shore. Indeed every nonempty proper subset (S) of the original damaged shore has (|N(S)|>|S|) by connectedness and regularity. Using any remaining vertices from that shore loses strictly more vertices of the undamaged shore. In each component of (K), the defect is isolated and compulsory. Applying the observation away from it gives precisely the row ({q=1}\cup\{d_0,d_1}). This also proves square-freeness for all faces involving the last coordinate.

## Counts

Each facet retains (mN/4-m+N/2) edges. For mixed faces first use the candidate missing sites ({q=0}), before removing the two defects from that set. Each has (m/2) incident directions of slope zero, all leading to another such site, giving (mN/8) candidate empty faces. Each added horizontal matching joins two sites with the same (q), and covers (N/4) of the candidates. The two matchings cover different faces. Each defect then removes (m/2-2) remaining candidates. Their removals are disjoint by their distance. The resulting count is (mN/8-N/2-m+4).

`python3 -B single_axis_defect.py` checks the edge and face counts and independently certifies axis uniqueness in dimensions 9, 11 and 13. The matching pairs bound the size of an independent set. Their equality with the row gives a maximum. Every maximum contains all unmatched sites and takes precisely one endpoint per matched edge. Propagating these forced choices and the independence constraints fixes every site. See `single_axis_defect.json` for the counts.
