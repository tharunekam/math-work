# Searching for long cycles in the full marked graph proof

The 41 entries in results.json use six path search strategies on the original 115,300-node proof. Each completed run checked the full graph tape, the 10,138 marked isomorphisms, and the final cursor. Run `node replay.mjs` from any directory, or pass one strategy name to reproduce only that group.

The prior search made 18,677,615 recursive visits. Excluding degree-zero and degree-one interior vertices reduces this to 15,572,891, with the same highest-label order and no per-node advice. Maintaining that mask throughout each walk brings the count down to 12,107,647 but also performs 9,622,449 neighbor eligibility updates when the minimum remaining depth is three.

A bidirectional search extends the endpoint with fewer unused neighbors. For length fifteen, deleting pendant branches except the two endpoints rejects 19,854 endpoint queries by the remaining vertex count. That variant makes 6,498,212 original forward calls for lengths three and seven, 4,253,689 bidirectional calls at length fifteen, and 2,883,351 leaf-trimming tests. Its 261,462 terminal common-neighbor reads are counted separately. These operations have different kernel costs. The two original signed packages and existing full stock check are independent of these measurements.

The third-edge tail of the bidirectional search checks adjacency between distinct neighbors of its current endpoints. The interior mask excludes both already-used endpoints. In the numerical reference, the full graph is undirected and loopless. Symmetry among candidate target labels is used only when the starting edge is unrestricted. Every mask, row iteration and meet-in-the-middle measurement remains available in the reproducible source.
