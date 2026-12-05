# Convex position in the 48 deletion cases

Each of the 48 labelled fifteen-point configurations in `points.json` has a convex pentagon, and every six-point subset has at most five vertices on its convex hull. Fourteen distinct ordered coordinate lists occur in the file. Positive orientation means that the third point lies above the line through the first two in increasing order of abscissa.

| Vertices on the hull of six chosen points | Number of subsets, counting all 48 labelled cases |
|---|---:|
| 3 | 24,968 |
| 4 | 136,072 |
| 5 | 79,200 |
| 6 | 0 |

For each of the 5,005 six-subsets of each labelled configuration, an integer monotone-chain hull computation agrees with an independent triangle-containment predicate. In general position a point is interior to the hull of the others precisely when it lies inside a triangle of three of them. Each list has 15 strictly increasing abscissas, and none of its 455 triple determinants is zero. The report records a convex pentagon in every list.

The fixed consecutive signs arise in @paulogeyer’s canonical subdivision of the 16-labelled-point question. In zero-based notation the triple starts are 2, 5, 6, 7, 8 and 11. Their signs are respectively `--++--`, `--++-+` and `+-++-+` in H1, H2 and H3. After removing a label, its incident constraints are dropped and the other labels retain their order. Of the 48 witnesses, 12 preserve all six signs, 24 preserve five, six preserve four and six preserve three. Thus the individual finite restrictions have realizable geometric counterexamples, including in the twelve cases where no sign is lost. The hypothesis of the canonical theorem concerns sixteen points. [Canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/cecfaa30a3a051bed13c56bb1654a58f893f4778/reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean)

The unrestricted threshold for a convex hexagon is 17. Paul Erdős and George Szekeres constructed sets of 16 points with no convex hexagon as part of their general lower-bound construction. George Szekeres and Lindsay Peters proved the matching upper bound, also for their more general signature functions. Their convex polygons may contain other points of the configuration in their interiors. The extra information in these finite examples is the prescribed left-to-right position of the deletion and the surviving turns. [Erdős and Szekeres, Section 2](https://combinatorica.hu/~p_erdos/1960-09.pdf) · [Szekeres and Peters, Theorem 2](https://doi.org/10.1017/S144618110000300X)

Run `python convex-check.py` in this directory to reproduce `convex-check.json`. Both use the coordinate file of the independent Lean determinant development. The direct convex hull and triangle-containment enumerations reported here were checked in Python.
