# Two diameter rhombi and their cross distances

**Correction.** See [the eight-chart orientation correction](PAIRED-RHOMBI-ORIENTATION-CORRECTION.md). A valid pair has just six cross lengths. The cardinality conclusions in this historical argument need a replacement proof.

Let a planar set be normalized at a conjugation-stable F25 place with Frobenius conjugation. Suppose two distinct occupied digits each contain four points forming two equilateral triangles of equal side r with a common edge, on its opposite sides. Their long diagonals have the common length D=√3 r and attain the global diameter. Among the sixteen distances between the two rhombi there are at least seven true values. If there are just seven, their long diagonal lines make an angle of 60° as unoriented real lines, hence have different residue directions, and the difference between the digit centers reduces along the normalized long-diagonal direction of one of the rhombi.

Here the direction of an internal segment is reduced after dividing by its common positive-valuation scale. The displacement between the two occupied digits is already a unit at the original normalization. Squared distances in the proof have the same equality pattern as ordinary lengths.

## Coordinates and first variation

Center and scale the first rhombus and orient its long and short axes. In orthogonal coordinates with squared norm 3x²+y² it has vertices (±1,0),(0,±1). Its long diagonal has squared length 12. The coordinate axes are actual orthogonal internal vectors with a rational squared-length ratio of three. Thus the coordinates of any physical vector are obtained by real scalar products in the existing field, without adjoining a real square root of three. Choose the signs on the axes of the other rhombus for consistent orientation. Its vertices are c+Rp, where p ranges over the same four points and R(x,y)=(ax−by,3bx+ay), with a²+3b²=1. The coefficients a,b are integral at the place: a negative common minimum valuation would yield a nontrivial zero of x²+3y² over F5 after dividing by that minimum, which is impossible. The real fixed residue field is F5.

In these scaled coordinates the vector c between centers has at least one component of negative valuation, since the original centers have distinct residue digits and both axes had positive valuation. Set X=3c_x, Y=c_y, U=aX+3bY and V=−bX+aY. For p=(x,y) of the first rhombus and q=(u,v) in the other frame, the squared cross distance minus |c|² is the dot product of (X,Y,U,V,a,b,1) with the integer row

$
 (-2x,-2y,2u,2v,-2(3xu+yv),6(xv-yu),3x²+y²+3u²+v²).
$

At the minimum negative valuation of X,Y all equal true cross distances must have the same leading code given by the first four terms of this row. Divide by an element of the minimum valuation and reduce. Try each nonzero residue pair (X,Y), and all six rotations a²+3b²=1 over F5, deriving U,V by the same formulas. This gives 36 undirected equality patterns after renaming colors, six up to independent endpoint sign choices in the two rhombi and interchange of the rhombi. The symmetry operations do not interchange the short and long axes of a single rhombus.

## Exhaustive exact elimination

For each of the six patterns enumerate every refinement into at most six or at most seven true colors. Within each color equate its integer rows exactly. The checker first discards a system if its augmented seven-column matrix has rank seven modulo 101. This witnesses rational rank seven, inconsistent with the final coordinate fixed to one. Every other system is reduced in full by fraction-free rational elimination, retaining all imposed row equalities. Exact rational row spaces are deduplicated only within their leading pattern.

| Maximum cross hues | Refined partitions | Consistent affine systems | Distinct affine row spaces across the six cases |
|---:|---:|---:|---:|
|6|27,470|19|19|
|7|131,780|476|92|

If b=0, the two long diagonals are parallel and equal. The midpoint separation c would then give two long-endpoint cross differences c±w with |w|=D and c≠0. Their mean squared norm exceeds D². This excludes the case. In all other surviving row spaces a,b are exact rational constants; test their exact norm equation. Next append the equations for U,V and repeat rational elimination. If X,Y are rational with denominators prime to five, both center coordinates are integral, which contradicts the distinct digits. When both are rational with a nonunit denominator, the surviving systems force a long-endpoint cross distance at least D; equality is also impossible because the cross edges have a different valuation from D in the original chart. The checker tests all four signed long-endpoint pairs by rational squared norms.

Every six-color system is excluded. Exactly two seven-color row spaces remain, exchanging compatible signs. In both, (a,b)=(−1/2,−1/2), Y=±1/2, and X is free. Thus the negative-valuation part of the center displacement lies along the long axis of the first rhombus after relabeling. Since b is a unit mod five, the two long-axis residue lines differ. The real unoriented angle is 60°. The full integer rows and exact elimination can be reproduced with `node paired-rhombus-cross-spectra.mjs`. The summary and both residual row spaces are in paired-rhombus-receipt.json.

## At least thirty-one true cross lengths

Suppose at least eleven different digits contain such diameter rhombi in the normalized 25-point residue plane. Every one of the four nonzero norm banks contains an edge between two of those digits, since the largest independent subset for one norm bank has size seven (SINGLE-NORM-TWENTY.md). Each bank therefore requires at least seven true cross lengths. The long directions of all rhombi have a common norm square class in F5: normalize their equal physical lengths by one real divisor of the common valuation. Rescaling individual directions by nonzero F5 scalars does not change their norm square class. For each of the two banks of the opposite square class, the displacement between any two adjacent rhombi cannot be parallel to a long direction. Both these banks require at least eight true lengths.

The two remaining banks cannot both have seven lengths. If they did, fix any residue line direction of the common square class. For every pair of rhombi on a line of this direction, exactly one member would have its long direction along that line. At least one must qualify by the seven-color result; both cannot qualify because their directions differ. No three members can satisfy this pair condition, as two of their Boolean direction indicators would agree. At most two rhombi could lie on any line parallel to the chosen direction and at most ten in its five translates. This contradicts the hypothesis of eleven or more. Hence at least three banks have eight or more hues and the fourth has at least seven.

## All 25 digits at n=64,65,66

Use FULL-SUPPORT-THROUGH-SIXTY-THREE.md and `node inner-diameter-cover.mjs --profiles 39 41` to restrict the nonmatching sizes. The sole shape at n=64 is thirteen digits of size four. At n=65 the nonsingleton multiplicities are (2,4¹³) or (3²,4¹²). At n=66 they are (2²,4¹³), (2,3²,4¹²), (3⁴,4¹¹), or (3,4¹³), with superscripts denoting repeated digit sizes.

Under the unique-rare assumption, exactly two lengths occur inside the digits. The shorter one needs at least n+1 edges. A two-site digit contributes at most one, a three-site digit at most three, and a four-site digit at most five. A four-site digit attaining five consists of two equilateral triangles sharing an edge, hence is one of the stated diameter rhombi. Compare the sum of these maxima with n+1: the resulting lower bounds on the number of rhombi are 13 at n=64; 13,12 at n=65; and 13,12,11,12 at n=66 in the listed order. The longer internal hue is indeed the global diameter: two abundant internal hues would require 2(n+1) pairs and all seven profiles have at most 81 internal pairs.

All 31 required cross hues would be abundant. Yet the maximum available numbers of cross edges at n=64,65,66 are 1,938, 2,002, 2,067, respectively, each below 31(n+1). This contradiction extends the full-support stable-F25 theorem to all cardinalities 25 through 66. The proof is an ordinary finite mathematical argument. It has no full Lean assembly.
