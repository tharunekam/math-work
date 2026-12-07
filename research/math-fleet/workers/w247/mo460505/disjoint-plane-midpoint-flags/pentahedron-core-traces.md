# Plane intersections with the 25 core points of a pentahedron

Let $C$ comprise the ten triple points of a five-plane pentahedron and the fifteen Steiner products of its opposite pairs. Each of the five original planes contains nine points of $C$. Each of the ten companion planes contains seven. Any **other** physical plane $F$ meets $C$ in at most **eleven** points.

If $F$ contains eleven points of $C$, then $F$ is noncyclic. Two possible incidence orbits remain, requiring respectively three and four distinct noncyclic companions. If $F$ contains ten points of $C$, one incidence orbit remains, and at least two companions are noncyclic. In all three cases every point of $F\cap C$ is one of the fifteen diagonal products, and every point of $F\setminus C$ is outside all five original planes. In particular a cyclic $F$ meets $C$ in at most ten points. With at most one noncyclic companion every such $F$ meets $C$ in at most nine.

## The 25-point coordinates

Number the ten triple points by the edges of a complete graph on five vertices. Two incident graph edges and the third edge of their graph triangle form a physical line. For two disjoint graph edges, their physical product is one of the fifteen diagonals. The five original planes $P_i$ and the ten companions $H(t)$ are as in the [companion construction](../five-root-plane-obstruction/FORCED-TEN-PLANES.md). Each $P_i$ contains six triple points and one full line of three diagonals. Its nine-point trace has exactly eight lines in either Steiner triple system of order thirteen. Starting from its six Pasch points, these eight consist of the four Pasch lines, three opposite-pair lines, and the diagonal line.

Inside a companion write $u,v,w$ for the three core edges disjoint from its generating core edge $t$, and write $a=tu$, $b=tv$, $c=tw$ for their physical products with $t$. The seven points have four prescribed lines. Across the 40 cyclic and 260 noncyclic pointed tables, their possible additional lines are $ubc$, $vac$, $wab$, and $abc$. The last occurs in 20 noncyclic tables. It gives a rooted mitre in $H(t)$. This is a condition on its local diagonal line. The [collisions of arrows](pentahedron-companion-marks.md) concern different incidence data and are unnecessary for the enumeration.

For another physical plane $F$, intersect its unknown trace on $C$ with each of these fifteen prescribed subsets. Every intersection has size at most three. Three points must be a possible line inside the named plane. The full trace is also closed under every one of the 30 compulsory physical lines on $C$. The [verifier](pentahedron-core-traces.cjs) generates every closed subset satisfying these conditions, then takes orbits under the 120 permutations of the original index set.

| Trace size | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Labelled traces | 1 | 25 | 210 | 870 | 2,005 | 2,733 | 2,430 | 1,625 | 810 | 400 | 140 | 90 | 5 | 15 | 1 |

## Completing a large trace to a physical plane

Suppose $F$ contains exactly two of the selected core points of some named plane $N$. Their physical product is in $N\cap F$ outside $C$. Two such residual points from different originals cannot coincide, since two originals meet along a line in $C$. A point required by an original and a point required by a companion cannot coincide for the same reason. Two companions indexed by disjoint graph edges also intersect in a prescribed line on $C$. For remaining pairs of companions, two different products sharing a factor cannot coincide, by cancellation in a Steiner quasigroup.

Assign the required products to the $13-|F\cap C|$ vacant positions in $F$, allowing all coincidences consistent with these restrictions. Name each residual position in order of first occurrence. For each assignment impose its lines and all compulsory lines of the trace. The verifier tries every injection of the 13 positions into each of the two order-13 Steiner systems. Two assigned points of a prescribed line force the third position. A clash in point images or an occupied inverse image rules out the injection. Full labelled line tables are deduplicated after all images have been tested. These are locally compatible completions, before enforcing any additional surrounding geometry.

| Trace size | Labelled placements in orbit | Companions forced to have a diagonal line | Cyclic tables | Noncyclic tables |
|---:|---:|---:|---:|---:|
| 10 | 20 | 0 | 0 | 0 |
| 10 | 60 | 2 | 0 | 0 |
| 10 | 60 | 2 | 2 | 10 |
| 11 | 60 | 3 | 0 | 1 |
| 11 | 30 | 4 | 0 | 4 |
| 12 | 5 | 4 | 0 | 0 |
| 13 | 15 | 6 | 0 | 0 |
| 15 | 1 | 10 | 0 | 0 |

For each passing table, all vacant positions are required by companion intersections. Each of the six exterior points of a companion is outside all five originals. This proves the assertion about the intersection with their full 45-point union.

## Multiplicity on the original ten triple points

The ten original triple points determine ten physical lines on triples of core points. Any three noncollinear core points generate one of the fifteen named planes. The five originals account for $5(\binom63-4)=80$ such triples. The companions account for $10(\binom43-1)=30$. With the ten core lines this accounts for all $\binom{10}3=120$ triples. Therefore every further plane meeting at least three core points meets them in exactly one of the ten core lines.

The full geometry has 1,463 planes, 143 through a point and 13 through a line. Each core line lies in exactly three named planes, so 100 of the 1,448 further planes contain a core line. The fifteen opposite-pair lines each lie in exactly three named planes, likewise giving 150 further planes meeting the core in two points. Subtracting the contributions from the named planes and those 250 planes from $10\cdot143$ core-point incidences leaves 760 further planes containing one core point, and then 438 containing none.

Run `node pentahedron-core-traces.cjs` to recompute the trace orbits and local completions. Together with the [71-point lower bound](pentahedron-seventyone.md), this gives incidence restrictions on any physical pentahedron.
