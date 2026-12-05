# The ten-vertex tetrahedron bound

For a tetrahedron-free, 3-uniform family (H) on (n) labeled vertices, sum the edge counts of its one-vertex deletions. Each edge survives exactly (n-3) deletions. A deletion therefore retains at least the ceiling of ((n-3)|H|/n) edges. To exclude a family of 76 triples on ten vertices, the successive deletion lower bounds are 54 on nine, 36 on eight, 23 on seven, and 14 on six. These are extremal thresholds at each smaller order.

All six-vertex tetrahedron-free families of size 14 form one isomorphism class. We index increasing triples in lexicographic order with least-significant bit standing for (0,1,2); the chosen representative has mask 261091. Pairs use the same convention. When a new vertex is appended, an old triple creates a forbidden tetrahedron exactly if all three pairs in that triple belong to its link. A link therefore corresponds to a hitting set of missing pairs. Adding a blocking constraint for each listed allowable link forces a missing pair inside that link. A refutation of the blocked integer system shows that each legal link contains every pair of some listed link, and the prescribed edge count gives equality.

| Vertices before addition | Number of old orbits | Required link size | Legal labeled extensions across the old representatives | Number of resulting orbits |
|---:|---:|---:|---:|---:|
| 6 | 1 | 9 | 25 | 4 |
| 7 | 4 | 13 | 34 | 6 |
| 8 | 6 | 18 | 3 | 2 |
| 9 | 2 | 22 | 0 | 0 |

The two nine-vertex representative masks are 17916298368533164046874403 and 3607389430744597176186659. Their failure to admit a 22-edge link excludes 76 triples on ten vertices. A family with more than 76 edges would contain a 76-edge subfamily, preserving tetrahedron-freeness. For the matching 75-edge lower bound use cyclic parts of sizes 4,3,3: 36 crossing triples, and 18+9+12 triples with two points in one part and one in its successor.

The complete set of 13 blocked linear systems has 275 binary nodes and 288 leaves. At every leaf an explicit nonnegative integral combination of the four-vertex restrictions, binary bounds, allocation constraints, and total missing-pair budget has zero coefficient vector and a negative constant. A pure Lean kernel verifier checks each combination. Isomorphism certificates list the exact vertex permutation, checked against every triple.

The finite value is historical. Sidorenko's survey attributes the values through nine vertices to Katona, Nemetz and Simonovits, the ten-vertex result to Stanton and Bate, and the 11–13 vertex values to Radziszowski and Zou. Zou's thesis directly describes its exhaustive extension computation.

- Jing Zou, *Computational techniques in Turan problems*, Rochester Institute of Technology, 1992. https://repository.rit.edu/theses/651/
- A. Sidorenko, *What we know and what we do not know about Turán numbers*, Graphs and Combinatorics 11 (1995), 179–199, Section 7. https://doi.org/10.1007/BF01929486
- Andrew Frohmader, *More constructions for Turán's (3,4)-conjecture*. https://pi.math.cornell.edu/~froh/sum3a.html
