# Seven-site rare distances by exact elimination

For seven distinct planar points, at least two realized lengths have multiplicity at most seven. Two independent symbolic programs now complete the finite search in [the four-site reduction](../six/seven-algebraic-reduction.md). Together with that ordinary reduction this gives a classification-free, computer-assisted proof of this one cardinality. The programs ran under Python 3.12.16 and SymPy 1.14.0. Producing a Lean theorem from the computations remains open.

There are 21 unordered pairs. A hypothetical failure has two lengths with at least eight edges each and a third with one to five edges. Four sites avoid the third length by the four-site reduction. Normalize the two frequent squared lengths to 1 and x in increasing order, and write y for the third squared length. The four-anchor determinant forces x to be 2, 3, 2+√3 or (3+√5)/2. Choose a noncollinear triple from these four anchors. The three squared edge labels a,b,c can be ordered by permuting the vertices. Thus there are four triangle label patterns for each x.

Place one triangle vertex at the origin, and call the other two vectors v and w with squared norms a and b. Write s=a+b−c and D=4ab−s². Since the triple is noncollinear, D is nonzero. For an extension point z with squared-distance code (d,e,f) to those vertices, put p=d+a−e and q=d+b−f. These are twice the inner products of z with v and w, so they determine z uniquely. Its squared norm is

    N(p,q) = (b p² − s p q + a q²)/D.

The code exists only if N(p,q)=d. The squared distance between two codes is N evaluated on their difference. There are at most 27 codes, and four different codes must serve as extension points. The 21 labels consist of three triangle edges, twelve anchor-to-extension edges and six extension-to-extension edges.

The [first program](anchor_search.py) imposes successive equations by taking polynomial greatest common divisors in ℚ(x)[y]. A unit gcd rules out a common root. It removes factors y, y−1, y−x, which cannot vanish at three distinct positive lengths. Zero polynomials impose no condition. It designates an extension with no y-label as the fourth anchor and adds the other three extensions in lexicographic order. It explores every edge label compatible with the current gcd and bounds the third class by five edges. Squared-distance admissibility imposes no floating-point test.

The [second program](enumerate_exact.py) factors all nonconstant code equations over ℚ(x). If none of the four extension points sees y at a triangle anchor, some extension pair realizes y and supplies a linear factor instead. For each possible irreducible factor it computes all realizable codes and their pairwise colors in the quotient field, then enumerates four-cliques. It does not require that the fourth anchor be designated. Both methods even allow nonreal algebraic candidates; overcounting cannot hide an actual counterexample.

Both searches found only the multiplicities (12,6,3), at x=3, and zero instances with both first classes of size at least eight. The first program counts ten labeled configurations because it designates a fourth anchor. The second counts six code cliques across the triangle labelings. These are computational multiplicities, not numbers of similarity classes. The actual unit regular hexagon with its center has six radius and six side pairs of length 1, six pairs of length √3 and three diameters. It attains exactly two rare lengths.

Run from this directory:

    python anchor_search.py
    python enumerate_exact.py

The captured outputs are [gcd-output.txt](gcd-output.txt) and [factor-output.txt](factor-output.txt). Both commands exited zero. The published classification already implies the same seven-site result: Theorem 1 of Erdős and Fishburn, *Maximum planar sets that determine k distances*, Discrete Mathematics 160 (1996), gives the regular heptagon and the centered regular hexagon as the only three-distance seven-site configurations. The heptagon has seven pairs of each of its three lengths. [Primary paper, p. 116](https://doi.org/10.1016/0012-365X(95)00153-N).
