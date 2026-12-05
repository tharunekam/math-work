# Three-point lines force a nonprojective point residue

There is no finite balanced three-dimensional Lobachevsky space with three-point lines whose point residues are projective planes. This includes abstract incidence structures, regardless of representability. The conclusion follows by combining the classification of Doyen and Hubaut, the Bruck–Ryser theorem on projective planes, and the nonexistence theorem of Cécile Huybrechts. The order-nine nonexistence and its maximal-arc argument were previously published by Huybrechts.

## Translation from the registered predicates

For a finite space satisfying the registered hypotheses, write k for the actual number of points on a line and m for the number on a plane. Each line has k=3 here. If a noncollinear triple lies in a plane P, its hull is a plane contained in P. Uniform plane size implies their equality. Thus three noncollinear points lie in exactly one plane. Every plane is closed under joins, every line has at least two points, and the four-point hull basis supplies four noncoplanar points. These are the point-line-plane axioms for a planar space.

Let s=(m−1)/(k−1), the number of lines of a plane through a point. Let t=(v−k)/(m−k), the number of planes through a line. These counts follow by partitioning the remaining points. The residue at O consists of its pencil of lines as points and its pencil of planes as blocks. Each residue line contains s points and each residue point belongs to t lines. Every two distinct residue points are on exactly one residue line. The geometric assertions are independent of any ambient projective coordinates.

If t=s, the residue is a projective plane of order h=s−1. Indeed it has 1+s(s−1)=h²+h+1 points, the same number of lines, and every pair of residue lines meets. The last assertion follows by counting the s(s−1) lines other than a fixed line that meet it. Conversely, if a residue is projective, its pencil and line cardinalities agree, giving t=s. Regularity makes this equivalence the same at every point. The planar space is locally projective in the standard sense. Equivalently, any two source planes through O have a common source line through O, so distinct planes are disjoint or intersect in a line.

In the classical orders notation, the first parameter is k−1, and the second is the order h of the projective residue. A local triple-line example consequently has orders (2,h). The registered parallel axiom excludes both projective and affine spaces, whose parallel multiplicities are zero and one respectively.

## The two possible residue orders both fail

Doyen and Hubaut's classification of finite regular three-dimensional locally projective spaces leaves, after the affine and projective cases, precisely h=k² or h=k³+k in terms of actual line cardinality k. Substitution of k=3 gives h=9 or h=30.

- For h=30, the Bruck–Ryser theorem requires 30 to be a sum of two squares since 30≡2 modulo 4. A sum of two squares divisible by 3 has both terms divisible by 9, as squares modulo 3 are 0 or 1. This would force 9 to divide 30, a contradiction. Even an abstract projective-plane residue of order 30 is impossible.
- For h=9, the space has classical orders (2,9). It has s=t=10, m=21 and v=183. Cécile Huybrechts proved that a three-dimensional locally projective space of these orders does not exist. Her theorem concerns the abstract incidence geometry. To see the connection to the maximal arcs in her argument, take a source plane P and a point O outside P. Its 21 points project injectively into the order-nine residue at O. A residue line corresponds to a source plane through O; that plane meets P in either zero points or one complete three-point line. Thus the image would be a maximal arc of degree three in the projective residue. The published nonexistence theorem applies.

As a result, in any remaining triple-line candidate one must have **t>s**, and hence every point residue contains disjoint residue lines. In the original space this says there are two planes through each point whose sole common point is that point. Indeed t≥s by counting joins from a residue point outside a residue line, and t>s in a 2-(r,s,1) design implies nonintersection of some residue lines. This conclusion applies only to three-point source lines. Larger-line locally projective branches require their own arguments.

## References

- J. Doyen and X. Hubaut, [Finite regular locally projective spaces](https://doi.org/10.1007/BF01110946), *Mathematische Zeitschrift* 119 (1971), 83–88. For the parameter formulas, see also Proposition 4.1 of [C. Huybrechts's 1996 paper](https://doi.org/10.1023/A:1022448616239).
- [Bruck–Ryser–Chowla theorem](https://mathworld.wolfram.com/Bruck-Ryser-ChowlaTheorem.html), in its projective-plane case.
- C. Huybrechts, [The non-existence of 3-dimensional locally projective spaces of orders (2, 9)](https://doi.org/10.1016/0097-3165%2895%2990009-8), *Journal of Combinatorial Theory, Series A* 71 (1995), 340–342.
- [The fundamental theorem for locally projective geometries](https://doi.org/10.1007/s10711-025-01066-7), section 3.6, for the dimension-three incidence axioms.
