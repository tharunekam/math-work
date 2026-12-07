# Rainbow four-cycles forced by the 13-plane axiom

Write c for the number of cyclic STS(13) among the 1,463 planes. In every hypothetical full (133,3,13) geometry at least

```
675906 + 180 c + max(0, 360 c - 204 * 1463)
```

pairs (P,Q) consist of a specified physical plane P and an unoriented four-cycle Q of exterior points whose four edge midpoints form a 4-arc of P. Each such pair has at least three choices of a root in P for which the central plane and its four satellite planes are all distinct, and the eight prescribed incident pairs share eight different rays. Opposite satellite planes may have additional intersections.

## Exterior graph

Fix P. Join two of the other 120 points when the third point on their line belongs to P, and color the edge by this third point. Each of the 13 points of P gives a perfect matching, so this simple graph has degree 13. If k(x,y) counts the common neighbors of an unordered pair of vertices, the sum of k is 120 times binomial(13,2), or 9,360. There are 7,140 unordered pairs. Each four-cycle contributes twice to the sum of binomial(k,2). Since binomial(k,2) ≥ k−1, the exterior graph has at least 1,110 four-cycles.

Three exterior edges in succession with labels from one line L of P force all four exterior vertices into the unique plane H containing L and the intervening exterior vertex. Any fourth edge label belonging to P is then in L, since H meets P exactly along L. This applies to a repeated color as well: repetitions occur on opposite edges, and the sequence of three colors a,b,a is contained in their line. Hence every cycle with a repeated color lies in exactly one such pencil; a cycle with four distinct colors has no collinear three.

For each plane H and line L in H, the cubic graph on H minus L whose three colors are L determines its contribution to each of the twelve other planes P through L. The individual two STS(13) tables give the following exact totals over their 26 lines.

| STS(13) type | Triangles in all cubic graphs | Squares in all cubic graphs |
| --- | ---: | ---: |
| Noncyclic | 32 | 54 |
| Cyclic | 52 | 39 |

Thus all pencil four-cycles count exactly 12(54(1463−c)+39c) across the specified planes P. Subtracting from the universal square bound gives 675906+180c rainbow cycles. A triangle of exterior points is likewise contained in a unique pencil since its first two edges select a line of P which must contain the third color. Therefore the total number of exterior triangles is 12(32(1463−c)+52c). The sum of k over adjacent pairs is three times this number. Beyond the basic bound binomial(k,2) ≥ k−1 use binomial(k,2)−(k−1) ≥ k−2 on adjacent pairs and nonnegativity on all pairs. There are 780 adjacent pairs per exterior graph, so the additional lower bound after dividing by two is max(0,360c−204·1463).

## Rooted interpretation

A set of four arc points in P has six secants. They cover at most ten points of P, because each secant adds at most one point to the original arc. Choose a root O outside these secants. For each edge of Q the plane spanned by O and that edge meets P in the ray joining O to its midpoint. The four midpoint rays are distinct. The rays from O to the consecutive exterior vertices are also distinct. For the two opposite vertex pairs, if their third point lies in P, the triangle rule places that third point on one of the six excluded secants. The four satellites therefore meet along four distinct exterior rays in cyclic order. The four spokes and four rim rays are all different. These are rooted flags with a distinguished plane and exterior cycle; different flags need not give different unlabelled sets of five planes.

Run `python3 cubic_squares.py` to replay the triangle and square counts of the two STS(13) tables. The lower bound concerns all geometries, regardless of their automorphism group. It restricts a possible geometry and does not establish existence or nonexistence.
