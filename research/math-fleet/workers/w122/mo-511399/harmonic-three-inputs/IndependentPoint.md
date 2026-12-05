# Independent rational direction on (4,21,1398037)

Use the monic chart Y²=(X+84)(X+5592148)(X+29358777), with X=117435108x and Y=117435108y. The point Q=(11655,1389991512) satisfies the equation exactly. Its normalized x is positive and fractional. It gives a fifth independent rational direction on a specialization of the four-mark family.

Take the seven columns T1,T2,P0,P2,P3,P6,Q in that order, where T1,T2 are the first two root points and Pj is the positive-ordinate point at the original input j. The rows below are multiplicative square characters (nonsquare=1) for the indicated X−e_j in the good-prime reduction. At a root X=e_j use the product of the other two differences. On infinity use 1. These are the standard homomorphisms E(Q)/2E(Q)→F₂ obtained by taking the two independent Kummer coordinates and applying the finite-field square characters.

| prime | factor j | seven bits |
|---:|---:|:---|
| 5 | 1 | 1001110 |
| 5 | 2 | 0010101 |
| 11 | 1 | 0110001 |
| 11 | 2 | 0001011 |
| 19 | 1 | 1011000 |
| 19 | 2 | 1000010 |
| 37 | 1 | 1101100 |

This matrix has rank seven over F₂. Consequently the five points P0,P2,P3,P6,Q are independent modulo torsion, and the rank is at least five. To see the independence modulo torsion explicitly, the two listed 2-torsion images are independent in E(Q)/2E(Q), while the rational torsion subgroup has 2-rank exactly two. The entire torsion image is therefore already accounted for. The fourth constructed mark at 16643 is a torsion translate of P0 up to sign. No assertion about a fifth integral mark follows from Q alone.

The point was found by an exact bounded search of denominator q≤80 and numerator X near roots and the four marked abscissae, with numerator offsets of absolute value ≤131072 in (anchor·q²+j)/q². Four fibers were checked, with 97081 surviving exact square tests on this curve. The other three fibers produced no additional independent character column in those windows. The accompanying script checks the point and extracts the certificate directly.