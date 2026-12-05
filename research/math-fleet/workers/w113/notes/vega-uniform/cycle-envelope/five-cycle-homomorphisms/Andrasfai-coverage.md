# Which original supports inherit the Andrásfai sparse-half theorem?

Exactly 8,072 of the 8,192 vertex subsets of the registered 13-vertex Vega graph are homomorphic to some Andrásfai graph $F_d$. Each one already maps to $F_3$, the graph on $\mathbb Z/8$ with edges of clockwise difference 3, 4 or 5. There are 27 inclusion-maximal positive supports: 26 on eleven vertices and one on twelve. The latter consists of every original vertex except number 4. The 120 negative supports are exactly those containing one of nineteen explicitly listed nine-vertex obstructions.

| Original support size | Admits an Andrásfai map | Admits no such map |
| ---: | ---: | ---: |
| 0–8 | 7,099 | 0 |
| 9 | 696 | 19 |
| 10 | 238 | 48 |
| 11 | 38 | 40 |
| 12 | 1 | 12 |
| 13 | 0 | 1 |

The positive result follows by checking original edges under 27 explicit maps and restricting to smaller supports. Here is a uniform obstruction to maps into the entire infinite family. In the standard cyclic labeling of $F_d$, its $3d-1$ vertices have edges at clockwise distances $d$ through $2d-1$. Map its vertex $j$ to the point $3j/(3d-1)$ on a circle of circumference three. For every edge the distance in each circular direction is strictly between one and two. Coloring a point by its integer part gives a proper three-coloring. Orient each edge from color $c$ to color $c+1$ modulo three. The fractional part strictly increases along this orientation, including across the wrap from color two to zero, so there can be no directed cycle. Every support admitting a homomorphism to any $F_d$ must admit a proper three-coloring with this acyclicity property.

On each of the nineteen obstructions, color the first vertex zero by cyclic symmetry. An independent verifier enumerates all $3^8$ remaining assignments. Across all nineteen it checks 124,659 normalized assignments. Only 376 are proper colorings, and every one has a directed cycle. The colorability obstruction therefore excludes maps to all $F_d$ simultaneously. Every original support either lies in one of the 27 mapped sets or contains one of the nineteen obstructions, with no overlaps between the two decisions.

Bedenknecht, Mota, Reiher and Schacht proved the sparse-half conjecture for all graphs homomorphic to an Andrásfai graph (Theorem 1.2). It follows that every normalized real weighting on any of our 27 positive original supports has a sparse half of unordered energy at most $1/50$. For rational weights, take an even common denominator, blow up the original vertices into the indicated numbers of twins, and project a sparse half of the resulting unweighted graph. For arbitrary nonnegative weights, approximate inside the same supported simplex by rational unit weights. A convergent subsequence of the associated half selectors preserves the box inequalities, mass and energy in the limit. [Bedenknecht, Mota, Reiher and Schacht, *On the local density problem for graphs of given odd-girth*, Theorem 1.2](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

Of the 8,072 positive subsets, 7,638 admit the stronger $C_5$ map, for which we obtained the explicit quotient bound and a complete equality criterion in the adjacent study. The other 434 inherit the upper bound through $F_3$. The 120 remaining subsets describe exactly the limit of a direct Andrásfai map on this literal 13-vertex adjacency matrix. This comparison keeps the graph-homomorphism implication and the original certificate for the full Vega weighting as separate mathematical results.

Run `node verify_andrasfai_supports.mjs C00PrimitiveGuard.lean andrasfai-supports.json`. It verifies the original graph digest, every positive map, all nineteen negative color experiments and every containment decision. For obstruction discovery the search removed sources of the proposed directed graph. The independent checker instead finds a directed cycle by depth-first search.

