# Rank tests and exact line counts inside maximal 27-arcs

Let M be the point-by-triple incidence matrix of a 13-point partial Steiner triple system. With at least 23 triples it has full row rank over the field of two elements. With at least 21 triples its ternary left kernel consists just of the constant vectors. Both thresholds are sharp for abstract partial systems.

For a class of n points, write D(n) for an upper bound on the number of triples using only those points. Taking the smaller of the point-degree bounds gives D(n)≤⌊n⌊(n−1)/2⌋/3⌋. At n=5 use D(5)≤2, since three triples with pairwise intersections of size at most one need at least six points. For n from zero to thirteen the resulting bounds are 0,0,0,1,1,2,4,7,8,12,13,18,20,26.

A nonzero binary kernel vector divides the 13 points into a zero class of size a and a one class of size b. Each triple is entirely zero or uses one zero point and two ones. The number of triples is at most D(a)+min{b(b−1)/2, a⌊b/2⌋}. Over all b>0 the maximum is 22, attained by the bound only for a=5,6,7. Twenty-two are possible with a seven-point Steiner subsystem on the zero class. Partition the edges of a complete graph on six one-points into five perfect matchings, and append a different zero-point to the three edges of each matching.

A nonconstant ternary kernel vector has three class sizes a≤b≤c with b>0. A triple must be monochromatic or use all three colors. A rainbow triple needs one of the ab pairs in the two smallest classes. Its other two points determine the third, giving at most D(a)+D(b)+D(c)+ab triples altogether. The maximum is 20, with equality in the bound only at class sizes (0,1,12), (3,5,5) or (4,4,5). For a sharp example, delete one point and the six triples through it from a Steiner system on thirteen points, and adjoin an isolated point in another color. These elementary arguments also apply when the partial system comes from an induced subset of a larger Steiner system.

## A split 27-arc has a unique Steiner 13-section

The secant triples of a maximal 27-point 3-arc form an STS(27). This triple system contains an STS(13) **if and only if its binary incidence matrix has a nonzero left kernel**. In that case its binary rank is 26, its ternary rank is 26, and its 13-subsystem is unique.

For a nonzero binary kernel element, let S be the zeros and H the ones. Through any h in H, every triple pairs another one with a zero, so |H|−1=|S|. The zero set therefore has thirteen points and is closed under the Steiner product. Conversely for a 13-subsystem, every pair from S has its third point in S. Through each s in S the other seven triples pair up the fourteen points outside S. The 91 resulting outside pairs exhaust all pairs in H, so its indicator is a binary kernel vector. Every binary vector orthogonal to all arc triples must vanish on S by the 23-triple bound. The pairs in H therefore force all its H-coordinates equal. This proves uniqueness. For a ternary kernel element the coordinates on S have a common value c by the 21-triple bound. Every distinct pair of H coordinates sums to −c, making all of them equal to c as well.

More generally, a nonconstant ternary kernel vector in an STS(27) has three nine-point fibers. Transversal triples use one pair of each pair of colors, and every cross-color pair must be covered. The three pair products of the fiber sizes thus agree, forcing three equal nonzero sizes. Consequently every thirteen-point subset meets at least two colors and spans at most 20 triples. The general connection between subsystems and binary and ternary rank is classical. [Baartmans, Landjev and Tonchev](https://doi.org/10.1007/978-1-4613-1395-3_3) · [Classification of STS(27) with a 13-subsystem](https://doi.org/10.1090/mcom/2945).

## Exact extremal census on the tabulated maximal arcs

| Direction design | Maximal 27-arcs | Binary rank of each STS(27) | Ternary rank | Maximum triples on 13 points | Maximizers in each arc |
|---|---:|---:|---:|---:|---:|
| Zagreb 1 | 13 | 27 | 24 | 18 | 30 |
| Zagreb 2 | 13 | 27 | 23 | 16 | 58,968 |
| Zagreb 3 | 13 | 27 | 23 | 16 | 58,968 |
| BHR, W247 A4, W247 V4 | 0 each | — | — | — | — |

For each actual block table, enumerate the ternary left kernel of the six-block incidence matrix and retain the zero-one vectors with 27 ones. Replication and pair counts force these maximal arcs to meet blocks in zero or three points, as in the [original split-arc calculation](../../disjoint-plane-walks/split-arcs.md). The prescribed cyclic permutation is transitive on the 13 actual arcs of each Zagreb design. For a representative arc, a nonconstant ternary kernel vector divides its 27 points into three groups of nine. The twelve internal triples on each group and the Latin square of 81 transversal triples describe the entire STS(27). Enumerate all 20,058,300 thirteen-subsets by their three nine-bit selection masks and add the internal and transversal contributions. The [complete histograms, witnesses, arc lists and ranks](rank-and-arc-data.json) record every value. Each of the 39 arcs therefore falls at least eight triples short of a Steiner 13-section.
