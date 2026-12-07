# Sharp signed terminal populations for the odd principal-systole 56 class

For odd n≥1341 whose principal congruence systole is 56, a mixed terminal sphere in the original signed four-generator Cayley graph of SL₂(Z/nZ) has at least **22 terminal matrices** and at least **640 penultimate matrices**. Equality in either bound occurs only at n=1713. Its signed diameter is 52, its two true split powers have exponents ±51, and its independently enumerated terminal and penultimate populations are exactly 22 and 640. Every other potentially mixed level in this class has at least **38 terminal** and **1034 penultimate** signed matrices.

There are 703 odd levels of principal length 56 in the complete census through 58. No additional odd level has principal length 57 or 58. Among these 703 levels only the following fourteen can have a mixed terminal sphere. The list gives every possible positive split exponent and the necessary signed diameter. Membership is a necessary condition. The later entries do not assert existence of a mixed terminal at that modulus.

| Modulus | Positive split powers | Signed diameter required |
|---:|:---|---:|
| 1713 | 51 | 52 |
| 1797 | 51 | 52 |
| 1805 | 51 | 52 |
| 1813 | 50 | 52 |
| 2005 | 51 | 53 |
| 2297 | 52 | 54 |
| 2351 | 53 | 54 |
| 2551 | 53 | 55 |
| 2623 | 53 | 55 |
| 2811 | 53, 54 | 55 |
| 2913 | 54 | 55 |
| 3117 | 54 | 56 |
| 3137 | 55 | 56 |
| 3189 | 54, 55 | 56 |

For each level the integral Euclidean frame in odd-56-frames-*.json gives a genuine mixed spelling of length a for a translation of centered magnitude b≥a. Appending unit shears excludes every split exponent k≥ceil((b+a)/2) through the cyclic midpoint. The verifier checks the actual sign, matrix product and cost of this spelling. The independent group-order and integral signed-ball volume test removes small k. There remain 9755 candidates.

The complete signed-circle computations at cutoffs 50, 52, 54 and 56 leave respectively 4586, 2561, 674 and 56 powers. Every transition retains the input levels and distinct candidate exponents. An equal or shorter mixed spelling eliminates both signs as a possible split. A negative translation known to exceed either candidate diameter eliminates that alternative. Conditional on D being the diameter, a lower bound at D is exact. Each negative terminal translation supplies two signed left rotations and two signed right rotations at height D−1, away from the circular translations. This follows from the original negative-translation formula 1+d_P(T^e S), its left version by inversion and reflection, and the equality of the two signed lengths for rotated matrices. Thus the circular counts give rigorous lower bounds on both signed populations.

Thirteen high residual levels are checked through radius 58 using exactly 7,049,150 integral projective halfwords. At n=3633 the only remaining circular possibility has k=56 and D=57, with 158 circular terminal matrices and at least 2646 predecessors. A later physical diagonal excludes this diameter. At level 2899 the diagonal unit 222 has projective distance above 56, ruling out the only other first-stage equality candidate. The known full physical spectrum at 1713 supplies both sharp equalities; this level already has strict unimodality throughout.

A separate projective meet-in-the-middle calculation tests twelve actual physical matrices. It enumerates the complete integral projective half-ball, reduces each matrix modulo n up to central sign, and stores the least word height of each physical class. If a target G is reached within C, track the cut after floor(l/2) letters of a shortest spelling of length l≤C. Its first endpoint X and residual X⁻¹G both lie in the half-ball of radius ceil(C/2), with total height at most C. Conversely each such cut realizes a genuine word. Exhausting the table with zero qualifying cuts therefore proves strict distance greater than C. The table retains the actual matrix, the physical half-ball population, and the complete search verdict for each obstruction. This independent computation includes the triangular target (132,66;0,132) modulo 2489 and the previously unresolved high diagonals (1037,0;0,1037) modulo 3633, (484,0;0,2725) modulo 3209, and (248,0;0,248) modulo 3237. The last two exclude D=56 and the first high diagonal excludes D=57.

Among all odd levels n≥1341 of principal systole at most 58, the fourteen rows and the previously verified levels 1663 and 1957 exhaust the possibilities for a mixed terminal. In particular every such mixed level is at most 3189. Together with the unrestricted classification of the 226 short odd levels, the bound implies that in a possible failure P<T with a mixed terminal population T≤1034, the remaining odd levels n≥1341 have principal systole at least **59**. The exceptional known n=1663, 1713 and 1957 have strictly unimodal full physical spectra. Consequently a folded right chart in this small mixed failure range has at least ceil(3·59/2)=89 projective right positions by the existing shortest-kernel-circuit incidence argument. This also applies with any smaller bound on T.

Run node verify-odd-56-sharp-mixed-populations.cjs for the certificate. Its --replay option regenerates the complete four-stage geometry, high signed circles, torus obstruction and twelve physical midpoint tests. The separate literal small-group controls for the midpoint method cover 64 modulus/cutoff combinations and 2102 physical targets.
