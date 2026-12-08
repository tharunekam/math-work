# Eight oriented charts and full support through 69

For a conjugation-stable F25 place with Frobenius conjugation, every full-support planar set of cardinality 25 through 69 has two distances each carried by at most n unordered pairs. This is an ordinary mathematical finite proof. The full-support results through 63 are in FULL-SUPPORT-THROUGH-SIXTY-THREE.md. The argument here replaces the incorrect six-orbit proof for 64 through 67 and extends it to 68 and 69.

## Corrected paired-rhombus theorem

Two diameter rhombi in distinct digits have at least six true cross lengths. If there are at most eight, their real long-axis lines differ by 60° modulo 180°. A six-length example is given in PAIRED-RHOMBI-ORIENTATION-CORRECTION.md.

Use the coordinates, rows and valuation-leading codes of PAIRED-RHOMBI-THROUGH-SIXTY-SIX.md. A relabeling of the signed endpoints must preserve the relative orientation of the two bases, so the total number of individual axis sign flips is even. Transposing the two rhombi is allowed. The 36 leading codes reduce to eight orbits. For each orbit enumerate every partition refining the leading code into at most five or eight parts. Cross-distance row equalities give a linear system in (X,Y,U,V,a,b,1). A nonsingular seven-by-seven minor modulo 101 gives immediate inconsistency, and all other cases are reduced using every imposed integer row. At five hues only one row space remains; it forces a=−1/2, b=1/6, violating a²+3b²=1.

At eight hues there are 715 remaining row spaces after deduplication within each of the eight orbits. The residue (a,b) in the chosen charts is (1,0) or (2,2). Thus 1+a is a unit. Put t=b/(1+a), so a=(1−3t²)/(1+3t²), b=2t/(1+3t²). It follows that t reduces to 0 or 4. Each row is converted using U=aX+3bY and V=−bX+aY into a row in (X,Y,1) with integer polynomial entries of degree at most two after clearing the denominator. The gcd of its three-by-three minors must vanish at the actual t.

The checker computes the primitive integer polynomial gcd by pseudodivision, removes powers of t in residue zero or of t+1 and 9t−1 in residue four, and checks that the remaining primitive polynomial evaluates to a nonzero residue. Four row spaces admit an apparent t=1/9; imposing a=13/14, b=3/14 and both transformed center equations makes all four systems inconsistent. Thus t=0 or t=−1. In the former case the long diameter segments are parallel. Their distinct midpoints are in distinct residue digits because two is a unit; the mean squared distance of the two oppositely paired long endpoints then exceeds D². In the latter case (a,b)=(−1/2,−1/2) and the axes have the asserted real angle.

Run `node paired-rhombus-cross-spectra.mjs`. The output for all eight charts is in paired-rhombus-oriented-receipt.json.

## Components in the 25-digit residue graph

Take the union of all norm banks with at most eight true cross hues and restrict that graph to the diameter-rhombus digits. A path in this graph uses one common real family of three unoriented long-axis directions separated by 60°. Since equal parallel diameters in distinct digits cannot occur, each connected component has at most three vertices.

The 25-point graph census exhausts all subsets containing digit zero, which every nonempty subset can attain by translation. For one norm the independence number is 7 and the largest induced set with components of order at most 3 has size 10. The corresponding maxima for two norms are 7 for both representatives {1,2} and {1,4}. Scaling norm values and taking the inverse ratio covers every pair. For three norms the maximum is 4. In particular eight or more rhombi force three banks with at least nine true hues; the remaining bank contains a rhombus edge and therefore has at least six. At least 33 true cross hues occur.

## Full-support multiplicities

The general inner diameter cover enumerates all partitions of t=n−25. The extended bound uses g(7)=16 and g(8)=19 from the [seven-distance classification](https://github.com/alonamit1729/planar-distance-sets/tree/g7-v1) and [eight-distance classification](https://hexagonmath.org/2610.00534v3). The earlier small-order unit and distance inputs are recorded in FULL-SUPPORT-THROUGH-SIXTY-THREE.md. Under the unique-rare supposition the global diameter is rare by the planar diameter bound.

| n | Residual profiles | Five-site pentagon exclusions | Rhombus profiles | Minimum forced rhombi | Maximum cross pairs in rhombus profiles |
|---:|---:|---:|---:|---:|---:|
|64|1|0|1|13|1,938|
|65|2|0|2|12|2,002|
|66|4|0|4|11|2,067|
|67|8|1|7|10|2,133|
|68|13|3|10|9|2,200|
|69|21|6|14|8|2,268|

Apart from (5,6,36) at 69, every residual profile has fewer than 2(n+1) inner pairs and contains a four-site digit. It must have exactly two inner lengths; three would already require two abundant ones, and four sites cannot be equidistant. One of the two must be rare, hence it equals the global diameter D. When a five-site digit occurs it is a two-distance regular pentagon. Its odd diameter cycle cannot coexist with the disjoint diameter edge in a four-site digit, because any two nonincident planar diameter segments cross and a segment crossing every edge of an odd cycle would require alternating sides.

In the remaining profiles each two-, three- and four-site digit contributes at most 1, 3 and 5 copies of the shorter inner length. A four-site digit attaining five is two equilateral triangles sharing an edge, the required diameter rhombus. The shorter hue needs n+1 copies. Subtract the total allowed short-edge deficit from the number of four-site digits to obtain the indicated lower bound. The 33 abundant cross hues would require 33(n+1) pairs, exceeding the indicated supplies.

## The (5,6,36) profile at 69

Let D and r be the two largest lengths in the large digit. The mass of D over all digits is at most 36+7+9=52, so D is the global diameter. The sharp five- and six-vertex unit-distance bounds are seven and nine, respectively. The large-digit mass of r is at most 54 by Vesztergombi's second-largest-distance inequality. Hence the total upper bound for r is 70. Uniqueness of the rare length forces equality in all three contributions.

Five sites with seven edges of length r have diameter at least 2r. To see this rescale r=1. The seven-edge graph contains a triangle by Mantel's bound of six edges for five vertices. The two remaining points contribute at least four edges, so one joins at least two vertices of this unit equilateral triangle. The fourth point is the reflected third vertex across the corresponding side. The four now form two unit equilateral triangles sharing an edge. The fifth point must have at least two unit neighbors in that rhombus. The long-diagonal endpoint pair already has both its unit-circle intersections among the rhombus vertices. For each unit pair the circle intersections are its two equilateral completions. The shared side already has both completions, while any new completion on a boundary side is two units from a different rhombus vertex. This proves the claim.

Consequently D≥2r. Fix a large-digit diameter pair A,B. Any other large-digit point with no length-D edge to A or B lies at distances at most r from both. Equality in the triangle inequality shows there is at most one such point, the midpoint when D=2r. Including AB gives at least 34 diameter edges in the large digit. Its r-mass is 54. Their sum would be at least 88, contradicting the planar bound 2·36=72 for the two largest multiplicities. Both inequalities used here are in K. Vesztergombi, [The two largest distances in finite planar sets](https://doi.org/10.1016/0012-365X(95)00202-8).

Run `node rhombus-support-through-sixty-nine.mjs` for the graph witnesses and the six cardinality rows. The expected output is in rhombus-support-through-sixty-nine.json.
