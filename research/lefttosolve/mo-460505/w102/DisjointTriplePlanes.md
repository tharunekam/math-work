# Every exterior point lies on three planes disjoint from a given plane

Fix a source plane P and any point O outside it in a finite balanced three-dimensional linear space with three-point lines and the Lobachevsky parallel axiom. At least three distinct source planes through O are disjoint from P. This is an abstract incidence result. It uses no projective representation or locally projective hypothesis.

Write s for the number of lines of a plane through one of its points and put n=s−1. Write m for the plane size, t for the number of planes through a line, and E for the number of planes through O disjoint from P. These counts are uniform by the given balance and the unique plane on a noncollinear triple. The latter follows from inclusion of triple hulls inside planes of equal finite size. Counting lines in P through a point gives m=2s+1=2n+3. From a point outside a line within P there are three distinct secants to the line and at least two disjoint parallels, so s≥5. Equality would give m=11 and 11·5/3 lines in P, which is impossible. Consequently n≥5.

The directions at O are the lines through O. Two different directions determine a unique plane through O. Each such plane contains s directions and each direction is on t such planes. Thus the number of directions is r=1+(s−1)t=1+nt. The total number of planes through O is rt/s.

The m points of P project injectively to directions at O. Each line in P gives a distinct plane through O meeting P in that entire three-point line. There are ms/3 such planes. At a point X of P, the direction OX belongs to t planes. Of these, s are exactly the planes arising from lines of P through X. The remaining t−s meet P at X alone. Indeed a second point of P would give a shared source line. Thus exactly m(t−s) planes through O meet P at a single point. This proves

$$
E=\frac{t(1+nt)}{n+1}-\frac{(2n+3)(n+1)}{3}-(2n+3)(t-n-1).
$$

Clearing the denominators yields

$$
3(n+1)E=3nt^2-3(2n^2+5n+2)t+2(2n+3)(n+1)^2.
$$

Set u=n−5 and z=6nt−3(2n²+5n+2). Completing the square gives the exact identity

$$
36n(n+1)(E-2)=z^2+12u^4+228u^3+1443u^2+3150u+639.
$$

Every term on the right is nonnegative, and the constant term is positive. Since n≥5, this implies E>2. Integrality gives E≥3.

The fixed-point, fixed-plane count specializes the counting method in section 4 of N. Durante, V. Napolitano and D. Olanda, [On regular planar spaces of type (k,n)](https://www.academia.edu/17923148/On_regular_planar_spaces_of_type), *Discrete Mathematics* 301 (2005), 66–73. That paper uses the zero-disjoint-plane case under a global intersection hypothesis. The argument above gives the lower bound for each pair O,P in the triple-line case.

DisjointTriplePlanes.lean formalizes the implication from the cleared incidence equality to E≥3. The geometric derivation of that equality is supplied above.
