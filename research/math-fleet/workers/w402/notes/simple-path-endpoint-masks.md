# Simple-path endpoint masks in the graph search

For a start vertex and a visited-vertex bit mask, the search returns one bit for each possible final vertex of a simple path of the requested length. The theorem `endpoints_iff` describes the result in both directions using an actual path, distinctness and avoidance of the visited set.

The graph corollary takes an injection on the finite set of graph names. A hit at depth 3, 7 or 15 together with a closing edge gives a cycle of length 4, 8 or 16 in the original graph. The proof builds the cycle as a subgraph embedding. The `cycle_of_ring` proof is the original accepted W402 lemma from signed reduction blob `0207256906daeedd91f7d0a4b0a53570640e9053`.

In the complete physical replay of the five remaining distances, 20,335 branch starts generated 193,673 growth states. An independently constructed simple-path search verified the vertex exclusions in those states. The new Lean module expresses that path criterion for arbitrary finite label sets. Its kernel replay is pending. The registered candidates and the already signed files retain their original statements.
