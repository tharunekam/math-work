# Two-colour diameter bounds for arbitrary digit multiplicities

At a normalized conjugation-stable F25 place with Frobenius conjugation, consider the occupied residue digits. If a digit repeats, the largest real distance internal to any digit is rare by the planar diameter theorem applied separately inside the digits. Every cross distance has valuation zero and hence differs from that rare length. We seek a cross length with at most n realizations. The no-repeat cases are already covered.

Dumitrescu and Guha, *Extreme Distances in Multicolored Point Sets*, Theorem 3(i), give at most |A|+|B| pairs of maximal cross distance between two disjoint finite planar sets A and B. Briefly, every point of B lies in the closed disks of the common maximum radius centered at A. Each contact beyond one per point of B can be charged to a distinct center of A by following the arcs of their intersection. Thus every normalized two-digit support has two rare distances, at every size. [The paper and its disk proof](https://doi.org/10.7155/jgaa.00080)

For a nonzero residue norm h let G_h have occupied digits as vertices and edges between digits at norm h. Equal physical cross lengths must have the same h. Either of the following suffices, independently of the sizes of the digits.

* Some nonempty G_h is a disjoint union of complete bipartite graphs and isolated vertices. Take the largest real length in this bank. In any contributing component it is the maximum cross distance between the unions of the digits in the two parts. Add the two-colour bounds over disjoint components.
* All four norm graphs are bipartite. Take the largest cross distance over all banks. Two-colour its bank's vertices and use that colour for every site of a digit. Every occurrence of the chosen length is bichromatic, and all bichromatic distances are at most that length. The two-colour diameter bound applies.

Every support can be normalized to contain 0 and 1 by an affine similarity over F25. The accompanying verifier enumerates supports under translation, nonzero multiplication and conjugation. With encoding x+5y in the form x²+2y² over F5, it tests the bipartiteness and completeness of each component. Counts of support orbits are:

| Occupied digits | All orbits | Orbits beyond both criteria |
|---:|---:|---:|
| 2 | 1 | 0 |
| 3 | 4 | 1 |
| 4 | 17 | 0 |
| 5 | 55 | 1 |
| 6 | 169 | 8 |
| 7 | 433 | 171 |
| 8 | 956 | 779 |
| 9 | 1776 | 1727 |
| 10 | 2817 | 2812 |

In particular **all four-digit supports are settled at every cardinality**. Among three-digit supports only the equilateral residue triangle (0,1,8) can escape; among five-digit supports only the full affine line (0,1,2,3,4) can escape. On three equilateral digits the maximal true cross distance would have to occur between every pair of digit classes: otherwise its actual digit-edge graph is bipartite and the second argument applies.

Run `node bichromatic-diameter-supports.mjs 10` for the displayed table, or pass 6 to print the eight exceptional six-digit representatives. The ordinary two-colour theorem is essential; an arbitrary multicolour farthest distance can have more than n pairs.