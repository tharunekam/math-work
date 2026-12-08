# Eleven lengths are necessary and sufficient on all 25 different residue digits

Let 25 Euclidean points have distinct normalized residue digits at a stable F25 place where conjugation acts as Frobenius. They determine at least eleven distinct positive lengths. There is an explicit configuration attaining eleven. Both assertions allow equilateral triangles and arbitrary ramification.

## Lower bound

Every one of the four nonzero norm banks contains at least two genuine lengths by SINGLE-NORM-TWENTY.md. With ten or fewer lengths, if a bank has four, each other bank has two. Normalize any edge of that enlarged bank to 0,1; the true bank counts then fit (4,2,2,2). Otherwise at least two banks have two hues. Normalize an edge of one of those to 0,1. The budget is bounded componentwise by (2,2,3,3), (2,3,2,3) or (2,3,3,2), allowing all locations of the second two-hue bank. Normalization is translation and division by the unit edge vector, a Euclidean similarity permuting the residue banks and carrying the chosen bank to norm one.

For each padded profile enumerate all normalized palettes and apply the ring/first-tangent alternative of SEVENTEEN-DIGIT-LIFTS.md. The nonaffine tangent search has zero twenty-five-site cliques in all four profiles. The affine increment test, applied to a twenty-four-site subset, excludes all allowed direction masks. For the three placements with two banks bounded by two there are twelve relevant affine masks each. For (4,2,2,2) there is one.

The only surviving ring cliques occur for (2,3,3,2), with exactly 100 visits. Each uses exactly the prescribed number of observed slots in every bank. Every observed slot therefore pins one true squared length. Two opposite equal side pairs with independent residue diagonals impose the integer parallelogram row (+1,+1,−1,−1) as proved in THREE-EXTRA-ALL.md. Reduce all such rows over F101. For every one of the 100 cases the rank is 22 on the 25 indexed sites.

Keep the pivot-producing original rows and the pivot columns. Their corresponding rational square minor is a unit modulo 101. For these 22 independent equations the three remaining coordinates are free, and the resulting rational nullspace basis reduces to the basis computed modulo 101. Each site coordinate column belongs to this nullspace, since all 22 equations are true physical relations. The integer row sums vanish, so the sum of the three standard free-variable basis vectors is the vector of ones. Translating the physical configuration leaves just two free vector coefficients U,V for all differences. For an edge whose first two basis-coordinate differences are a,b, its physical squared length is the linear form with coefficients (a²,2ab,b²) in the three real quantities (|U|²,U·V,|V|²).

For each pinned code, equate these forms for all of its edges. On every one of the 100 cliques the resulting three-column matrix has rank three modulo 101. The lifted rational matrix also has rank three, since its entries have denominators invertible modulo 101. Therefore |U|²=|V|²=0, contradicting distinct sites.

## Attainment

Use the triangular lattice with squared norm x²+xy+y² and coordinates x+y exp(iπ/3). For each fixed x the following list specifies all integer y values.

| x | y |
|---:|---|
|−4|2|
|−3|−1,0,1,2|
|−2|−1,0,1,2,3|
|−1|−2,−1,0,1,2|
|0|−3,−2,−1,0,1|
|1|−2,−1,0,1|
|2|−2|

Their 25 pairs (x mod 5,y mod 5) are distinct. The Eisenstein ring has F25 residue at 5 because the discriminant −3 is a nonsquare mod 5. Its complex conjugation reduces to Frobenius. Directly checking the 300 unordered pairs gives squared lengths
$
1,3,4,7,9,12,13,16,19,21,28.
$
In particular the lower bound is attained for a genuine stable-place configuration.

Run `node full-plane-eleven-lengths.mjs`. It includes both rank computations, all four profile scans, the affine coverage counts, and the exact integer witness. The finite computations are exact. The lower-bound assembly has not been checked in Lean.
