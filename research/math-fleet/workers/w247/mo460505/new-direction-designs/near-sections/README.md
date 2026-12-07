# A 13-point 3-arc has at most 24 triple secants in all six tabulated direction designs

In each of the three Zagreb Steiner 2-(66,6,1) designs, the Banakh–Hetman–Ravsky design, and the two [W247 designs](../README.md), every set of 13 points that meets every block in at most three points induces at most **24** triples. Each design has an explicit example with **22**. The exact maximum for each lies between these numbers.

A Steiner 13-section in the original 133-point geometry would induce 26 triples. The previous [exact section test](../SECTIONS.md) and historical [catalogue search](../../catalogue-extremal-projections/) exclude 26 in the six models. Here even a configuration missing just one triple is excluded. In a 13-point packing with 25 triples, exactly three pairs are absent. At every point the graph of absent pairs has even degree because each triple through the point accounts for two pairs. A simple graph with three edges and even degrees is a triangle. Adding that triangle gives a Steiner triple system of order 13, and the three missing pairs determine it uniquely.

There are two labelled template types up to isomorphism. The checker enumerates every automorphism by testing the images of the generating points 0, 1 and 3 and closing under the Steiner product. Removing one triple gives two deletion orbits in the cyclic system and eight in the noncyclic one. Each of the ten partial templates retains a Pasch, consisting of four triples intersecting pairwise at six distinct points.

A target embedding sends those four triples to four blocks with six distinct pairwise intersections. The program enumerates all such target quadrilaterals and reduces by the actual point permutations preserving each table. For every orbit representative, all 24 assignments of its four blocks to the four template triples are tested. This fixes the images of six points. The other seven points are then tried in an order where each lies on 1, 1, 2, 3, 4, 5 and 5 already determined pairs, respectively. The first two steps try every point of the required block. Subsequent steps use its intersection with a second required block, enforcing all remaining incidences and all nonincidences with assigned pairs. Injectivity is checked at every step.

| Design | Physical quadrilaterals | Quadrilateral orbits | Completed 25-line embeddings |
|---|---:|---:|---:|
| Zagreb 1 | 53,053 | 4,081 | 0 |
| Zagreb 2 | 52,884 | 4,068 | 0 |
| Zagreb 3 | 53,729 | 4,133 | 0 |
| BHR | 51,680 | 2,605 | 0 |
| W247 A4 | 52,032 | 4,377 | 0 |
| W247 V4 | 51,460 | 12,970 | 0 |

Two planted controls, one obtained from each abstract STS(13) type, recover their planted 13-points after deleting one line. The [complete numerical record](near25.json) supplies every partial search depth, each 22-line witness and its block-intersection profile. The [checker](near-sections.cjs) reconstructs all six tables from the [historical bases](../../direction-design-reconstruction/historical-bases.json) and the two literal W247 block tables. Run `node near-sections.cjs` from this directory. An optional design index from 0 through 5 restricts the replay to one row.
