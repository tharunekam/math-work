# Two independent additional squares above the triangular seven-distance palette

Let H={1,3,4,7,9,12,13}. Let 0<x<y be distinct from H. In any finite planar set whose realized squared distances are H∪{x,y}, one submaximal squared distance occurs on at most as many unordered pairs as there are sites. The maximal squared distance also satisfies this bound by the planar diameter theorem. More generally, fix independent finite planar sets with all their within-set distances in that palette and with every palette entry realized somewhere. A single submaximal entry satisfies the bound summed across those sets.

In particular this excludes a nine-distance counterexample to Erdős 132 containing any of the 81 triangular fourteen-point seven-distance models. They all have this same spectrum up to similarity, as follows by applying the axial norm to the coordinates in [Amit–Claude's frozen source](https://github.com/alonamit1729/planar-distance-sets/blob/f60293a1805d5574a842e128c09d9d1d884dc78c/seven-distances/fourteen/result.json).

## Radius equations

Three distinct sites on a common circle of squared radius R form a nondegenerate triangle. Its three squared lengths a,b,c satisfy

    R[4ab−(a+b−c)²]=abc.

A distance occurring more often than the number of sites has a vertex of degree at least three. Across independent sets, if the sum exceeds the sum of the set sizes, some set contains such a vertex. Direct substitution over the 84 unordered triples from H rules out every triple at each of R=9 and R=12. Consequently any counterexample supplies a triple containing x or y at each of these two R.

One unknown square z at all three positions gives z−3R. With two occurrences of z and old square a, the equation is z²−4Rz+Ra. With one z and old a,b it is Rz²+[ab−2R(a+b)]z+R(a−b)², cancelling z if a=b. Use each of x and y for z. Two x and one y give x²−4Rx+Ry. Interchanging the unknowns covers the other multiplicity. One x, one y and old a give

    Rx²+(a−2R)xy+Ry²−2Ra(x+y)+Ra².

These give 79 distinct primitive curves for each R. Every counterexample belongs to at least one of the 6,241 intersections.

## Root enclosure

For each pair use polynomial resultants in both coordinates. For polynomials Ay²+By+C and Dy²+Ey+F the eliminant is (AF−DC)²−(AE−DB)(BF−EC). When both are linear use BF−EC. If one is constant in y, use that constant; if both are independent of y, the opposite-coordinate resultant tests compatibility. Both coordinate eliminants are checked to be nonzero; when both equations depend on only one coordinate they have no common root. Extra eliminant factors only enlarge the search.

Remove zero roots and isolate all remaining positive roots using integer Bernstein control points on [0,2+floor(max absolute nonleading coefficient / absolute leading coefficient)]. The degree is at most four. Every midpoint subdivision uses the exact de Casteljau identities with positive common scaling. A control polygon of one sign certifies that its only possible zeros are endpoints, which are retained. Enclose every undecided terminal segment with outward rounding on the 2⁻⁸⁴ grid, including any interval which cannot be bisected exactly. Cartesian products of these enclosures are retained whenever x≤y is possible and outward interval tests do not already exclude an original equation. Exact equality x=y can be retained as a harmless enlargement. The replay retained 6,049 ordered boxes from 778 normalized positive-root eliminants.

## Physical tests

Test all unordered triples from the full palette against the radius equation using outward integer intervals. In 5,915 boxes x forbids every triple. In 43 more boxes y forbids every triple and lies strictly below 13. Every component then has maximum degree two for the indicated submaximal hue.

For each remaining box and target R=9 or 12, enumerate its possible neighbor triangles A,B,C. Put a=AB², b=AC², c=BC², d=a+b−c. For any site X record coordinates u=2(B−A)·(X−A), v=2(C−A)·(X−A). These are fixed by the three distances from X to the anchors: u=a+AX²−BX² and v=b+AX²−CX². The Euclidean squared norm of a coordinate difference is

    (bu²−duv+av²)R/(abc).

Indeed the inverse Gram denominator is 4ab−d²=abc/R. It is strictly positive for every candidate triangle in use. The anchor coordinates are (0,0),(2a,d),(d,2b) and the common radius center is (a,b). All other sites have one of the finitely many ordered palette triples as their distance labels. They inject into these labels because a nondegenerate triangle determines a point by trilateration. Generate a vertex for every triple whose predicted norm may match the first distance. Draw a candidate edge whenever its outward norm interval meets any palette interval, and count an edge as R whenever it can equal R. This gives an upper bound for every true realization, including uncertain or duplicate geometric candidates. Enumerate compatible cliques containing the four anchors. In each clique subtract its site count from the number of candidate R edges. Whenever the excess is at most zero for every anchor-triangle choice, that hue has at most the number of sites in every component. Components without such a triangle have maximum degree at most two. The same hue therefore works simultaneously for all components in a box.

| Certificate stage | Count |
|---|---:|
| Input curve systems | 6,241 |
| Ordered candidate boxes | 6,049 |
| No three-spoke pin for x | 5,915 |
| No three-spoke pin for y below 13 | 43 |
| Clique bound succeeds for square 9 | 90 |
| Clique bound succeeds for square 12 | 1 |
| Anchor-triangle searches made | 92 |
| Clique visits | 102 |
| Largest tested clique | 6 |
| Unresolved boxes | 0 |

Replay with `node two-independent-squares-triangular-core.mjs` in this directory. The exact JavaScript source and recorded output are adjacent; all polynomial coefficients, endpoints, and outward-rounded arithmetic are integers. The program throws on unresolved boxes or a nonpositive interval divisor. The archived grade was executed as JavaScript in V8. This is an ordinary finite certificate. A native Lean port of the two-variable elimination and clique certificate remains open.
