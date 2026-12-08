# Two rare distances on a decagonal system of rays

Let A contain at least five planar sites on the ten rays of a rotated regular decagon around o, optionally including o. Suppose the squared radii of its noncentral sites have rational pairwise ratios. Then **at least two positive distances occur in at most |A| unordered pairs**. Both the number of occupied radii and the cardinalities on the rays are unrestricted.

The preceding radial-class reduction shows that a counterexample would, after a single similarity, have all radii in Q or √5 Q. A configuration of size at most ten is already covered by the worker's stock Lean five-through-ten result. Assume n≥11 and let the two radius types denote these two rational squareclasses.

Every squared distance in Q is rare. Indeed a noncollinear pair makes a rotation of order five or ten, whose trace is (±1±√5)/2. Multiplying it by a product of radii of the same type or opposite type leaves a nonzero irrational coefficient. Thus a rational squared length can occur only on the five radial lines or at their common center. A single distance on m points of a line occurs at most m−1 times, by orienting edges in the increasing direction. The sum over lines is at most n even if the center occurs on all five. If o is a site and there is only one rare distance, every noncentral site must be on one circle centered at o because each center-edge is rational squared. The resulting circle-plus-center configuration has two rare distances by the established circle result. We can therefore assume o is absent.

There are ten cells indexed by the five lines and the two types. Two sites in one cell give a positive rational squared distance. Three sites in one cell give at least two such distances by measuring from an endpoint. Hence a one-rare counterexample has at most two sites per cell, and, since n≥11, its unique rare distance is rational squared. Every noncollinear pair has a frequent squared length.

## A frequent length forces particular products

Write a nonrational squared length as ξ+c√5, where ξ and c are rational and c≠0. Put f=ξ/|c|. For a pair making this length, normalize its two squared radii by |c|, denoting them by x and y. The cosine rule gives the exhaustive rows

| type of pair | xy | x+y |
|---|---:|---:|
| same type, noncollinear | 4 | f−1 or f+1 |
| opposite types, noncollinear | 20 | f−5 or f+5 |
| opposite types, collinear | 5/4 | f |

For example on different lines with two same-type radii the physical product of radii is 2|c|; in different types it is 2√5 |c|. On the same line in different types it is √5 |c|/2. These follow at once from T(u)=(±1±√5)/2 or T(u)=±2.

A fixed product H and sum determine one unordered radial pair. For a fixed radius at a fixed product the other radius is unique, even when the sum has two possible offsets. If the set of *all* unordered radial pairs representing this squared length forms a matching, with a loop permitted at a radius, the length is rare: for different radii the number of edges between them is at most twice the smaller ring size, and for a loop it is at most the ring size. This uses that the unsigned angle is fixed by the length and the radii. Summing over the disjoint radii gives at most n. Therefore a frequent squared length must share a normalized radius x between two rows of different products H,J and sum offsets s,t. Subtracting the two sum equations yields

    x=(H−J)/(s−t)>0,       f=x+H/x−s.

All possible overlaps are (x,f)=(4,4),(8/3,31/6),(11/4,141/44),(15/4,49/12).

## No triangle of same-type radii

For a noncollinear same-type pair write t≥1 for the ratio of the larger to the smaller radius. It is rational. Since xy=4, the corresponding sum condition says 2(t+1/t)=f±1. Solving the eight monic quadratics for the four permitted values of f yields exactly t∈{4/3,11/8,2}. The product of any two members of this set belongs to none of the three. In particular three positive radii cannot have all three pairwise larger-to-smaller ratios in the set, including the case of repeated radii where t=1 is already excluded.

In a one-rare counterexample all noncollinear pairs must be frequent. If three distinct lines carry sites of one type, select one site on each. Their radii contradict the preceding product test. Each type therefore occupies at most two lines, and each of its cells holds at most two points. This bounds n by 2·2·2=8, contradicting n≥11.

All finite ratio calculations use exact rational arithmetic. [Checker](https://github.com/tharunekam/math-work/commit/82d032a67a5185307485b391ec606efe9f1a5788) · [Four overlaps and empty triangle list](https://github.com/tharunekam/math-work/commit/74f6985b6fe7710e01f3867a7528ada300b0d056) · [Radial-class reduction](https://github.com/tharunekam/math-work/commit/63e0961fc52c6ecf0586f39ab8f9a59879078c62).

Combined with the two-frame reduction, a counterexample with torsion directions and commensurable squared radii must now lie on a single rotated set of twenty-four rays. The argument above is an ordinary proof. The full decagonal implication and the unrestricted root are separate from the smaller kernel-certified computations.
