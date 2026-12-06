# Minimum orders for Hamiltonian graphs containing a 16-cycle

Among simple cubic Hamiltonian graphs that contain a 16-cycle and avoid cycles of lengths 4 and 8, the least order is 24. If one vertex may have degree 2 and all others still have degree 3, the least order is 23. These statements have two independent finite enumerations for the exclusions and explicit witnesses for attainment. Both remain computational results outside Lean.

Fix a Hamiltonian cycle and label its vertices cyclically from 0. A vertex of degree 3 needs exactly one chord, while a vertex of degree 2 has no chord. The chords therefore form a matching on the eligible vertices. At even order they cover every vertex, by parity. At odd order rotation puts the unique degree-2 vertex at 0. A 16-cycle requires at least 16 vertices. At orders 16 through 22, exhaustive matching extension from the Hamiltonian cycle finds zero completions that avoid a 4-cycle and an 8-cycle. This excludes all graphs in the stated classes at those orders, even without requiring a 16-cycle. Cubic graphs also have even order.

The recursion picks the first unmatched vertex and pairs it with each eligible nonneighbor in turn. A proposed edge may be discarded precisely when the existing graph has a simple path of length 3 or 7 between its endpoints. Each surviving completion is visited exactly once. A second search used bitsets, chose the vertex with the fewest eligible partners, and reproduced all seven exclusions. The JSON preserves both sets of node counts. The replay independently checks adjacency symmetry, degrees, the three displayed 16-cycles, and every simple-cycle count for each witness.

| Order | Degree multiplicities | 16-cycles | Hamiltonian cycles |
| --- | --- | ---: | ---: |
| 22 | one vertex of degree 2, twenty of degree 3, one of degree 4 | 161 | 4 |
| 23 | one vertex of degree 2, twenty-two of degree 3 | 111 | 2 |
| 24 | all twenty-four vertices of degree 3 | 330 | 12 |

The 22-vertex example records why the maximum-degree hypothesis matters. W402's registered theorem has different hypotheses and an upper bound of 21 vertices.

Run `node research/math-fleet/workers/w402/search/hamiltonian_short_cycles.mjs` from the repository root. The matching census and the three adjacency matrices are in `checker/hamiltonian-short-cycles.json`.
