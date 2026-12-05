# Erdős 64, cycles of length eight at orders 13–20

The canonical step is `Erdos64.erdos_64.R4.H1.R1.H1.R1.H1`. Upstream commit `91fb9c2dc8174c34f345dc48e8310df4a6f527dc` has reduction blob `e0fd3636f31f6e496a5c537e711d8a9045e3bb6c`.

1. For orders 13 and 14, the twelve non-returning two-edge walks from a vertex have distinct endpoints by absence of a square. Its uncovered incident edges occur in an even number since its covered incident edges are paired by triangles. There is room for at most one uncovered edge. Every edge therefore belongs to a unique triangle, which would force three to divide the number of edges, twice the order.
2. For orders 15–20, fix one vertex and name its four neighbors first. Edges among its neighbors form a matching. The remaining distance-two neighbors in the four branches are disjoint. Name these next, then the unused vertices. This leaves three rooted templates at each order, indexed by the number of edges of the matching.
3. Enumerate extensions of each template maintaining degree at most four. A candidate edge may be skipped permanently if an existing simple path of length three or seven already connects its endpoints. A vertex with fewer than four possible neighbors rules out the extension. Branch on the choices needed to saturate a vertex. Each pruning test must be justified for every extension and the completeness proof must include the template relabeling. Record counts separately at every order and template.
4. Build the bridge to the exact Lean statement and verify the complete file in the pinned checker. The author's prior count of 16,061 graphs is a comparison and does not certify our exhaustive search.

The initial Lean file joins the two ranges. No part has been claimed kernel-checked. The only computational assumptions permitted in a final submission are Lean's standard kernel-checked finite evaluation and the upstream axiom whitelist.
