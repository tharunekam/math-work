# One-move completion of every prescribed-empty 55-edge Q5 graph

Every labeled square-free 55-edge subgraph of \(Q_5\) with a prescribed empty face reaches a covered 56-edge graph in one three-axis selector exchange. It also reaches one in a single four-axis exchange. The resulting graph has the unrestricted maximum edge count in dimension five. Cube automorphisms carry the prescribed face to any other face.

The starting catalogue in `q5_empty55_direction_paths.json` has 45 orbit representatives with total multiplicity 1,736. The prior enumeration and the 56-edge upper bound are documented in `q5_empty55_direction_moves.md` and `empty_face_optima.md`. The computation here tests all embedded exchange masks from `face_templates.md` on each representative. Because every family of masks is invariant under cube automorphisms, the maximum attained in one move is constant on each starting orbit.

| Free-edge family | Distinct masks | Labeled starts with highest covered count 55 | Labeled starts reaching 56 |
| --- | ---: | ---: | ---: |
| Whole direction | 5 | 768 | 968 |
| Two-axis corner | 40 | 192 | 1,544 |
| Three-axis selector | 120 | 0 | 1,736 |
| Three-axis majority | 40 | 192 | 1,544 |
| Four-axis pattern | 60 | 0 | 1,736 |

For example, the start `0xf69ff96ff69f3dec6bb4` cannot reach 56 in one whole-direction or corner exchange. The selector mask `0x333300005a5aaaaa` allows replacement by `0xf69ff96ff69f3ffc6996`. The four-axis mask `0xc3c3a5a55a5a6666` permits the same endpoint. Edge bits are ordered by direction and then increasing lower endpoint.

For each mask the checker builds the bipartite graph on moving edges directly from the 80 faces. A fully frozen empty face makes global coverage infeasible. For all other masks, the two frozen edges of each affected face determine the directed constraints. The checker computes transitive closure, uses augmenting paths for a maximum matching of the reachability graph, and takes alternating paths from unmatched left vertices to recover an optimal replacement via the Hall deficiency formula. Every reconstructed graph is separately checked against all 80 face masks for square-freeness and coverage. Its moving-edge count is checked against the matching upper bound, and its differences from the start are checked to lie inside the chosen mask. The independently reconstructed whole-direction optima agree with every row of the earlier catalogue.

Run `python3 -B q5_template_moves.py` alongside the starting catalogue and compare stdout with `q5_template_moves.out`. The script verifies the input Git blob identity before computing the optima. The general matching theorem applies to larger cubes, while the one-move conclusion above is for the specified Q5 family.
