# A second explicit matching cover

Label 2277420 equals the sum of labels 8404992 and 10649644. In the quotient of the seven-dimensional matching Selmer summand by the five control classes, 2277420 and 10649644 are independent. An exact point of the original conic for 2277420 is stored in point2277420.gp, in the same integral basis and normalization as the first certificate.

The discovery calculation changed the conic reversibly to X²−AY²=BZ² over the pair field, with field norms −90 and 59370 for A and B, respectively. PARI found an element of the relative quadratic extension of norm B. Its exact coefficients satisfy the displayed equation. Mapping it through the recorded ternary transformations recovered a point of the original matching conic.

The certificate requires no relative class group computation. It evaluates the stored point on the marked-matching conic built from mask 2277420, parametrizes all its points, checks the nonsingular quartic and polynomial map to the elliptic curve, and establishes the K-rational change to common Jacobian invariants. Run the earlier verify.py with --mask 2277420 and the PARI runtime supplied using --gp. The resulting cover2277420.json has exactly the same I and J as cover10649644.json.

This construction supplies the two different binary quartic inputs needed by a Cassels–Tate calculation. Neither a pairing value nor any reduction of the rank bound follows from constructing the quartics.
