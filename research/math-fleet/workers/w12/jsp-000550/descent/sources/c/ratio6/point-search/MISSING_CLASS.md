# The missing-class torsor for the coefficient-six overlap curve

The unramified-twist packet exhibits three independent classes in the 2-Selmer group of the overlap elliptic curve over the degree-15 pair field. Two come from known points. The third is the Kummer image of H40 on the other twist. This packet records finite searches for a point in that class.

Let χ = δ43/δ40 and M = K(√χ). The two elliptic curves are isomorphic over M. Their known control subgroups belong to the plus and minus eigenspaces of quadratic conjugation. In their joint rational span the plus part has rank two. Traces, sums, and passage to finite index cannot add a third independent point to this part.

Write H40 = (u,v) on Y² = X³ + AX² + DX + F. The norm torsor has equation

    χ w² = s⁴ − 2(A+3u)s² − 8vs + (A+u)² − 4(D+Au+u²).

A K-point on the torsor gives an E43(K) point in the missing class. Over M, the two residual intersections of the line through −H40 of slope s are conjugate points R and σR with sum H40. Their difference is anti-invariant, hence rational on the other twist. The Kummer identification is given in the transfer certificate.

The Weierstrass search uses an integral E43 model with explicit coefficient arrays in the integral basis. Replay checks c4, c6 and field squareness of the isomorphism scale. The original discovery used weighted lattice reduction of the integral basis with a nonunit scale, followed by centering the first three coefficients. At 48 degree-one places the ordinate discriminant and every reduced linear component of the cubic Kummer map constrain the abscissa. Possible masks form h40 + span(b,h43). Vanishing Kummer residues are retained. All 129,140,163 presentations with 15 numerator coordinates in {−1,0,1} and denominator in {1,2,3,4,5,7,8,9,12} fail the filters.

For the separate search on the quartic, eight combinations of B40 and H40 supply slopes for which the untwisted discriminant is a square, each checked from the residual chord. Six different triples give six changes of projective coordinate sending 0,1,∞ to those slopes. At the new origin, the scalar used to normalize the equation of the quartic is a square. At 46 degree-one places the program computes permissible residues in all six charts. Among all 159,643 reduced rational parameters with numerator absolute value at most 512 and denominator at most 256, each fails in every chart. The same holds for all 43,046,721 integral-basis parameter presentations with numerator coordinates in {−1,0,1} and denominator 1, 2 or 3.

Global solubility of the torsor remains open. Finding a point would give a third independent direction for the 173-adic calculation. A full elliptic rank bound and an enlarged saturated subgroup calculation would still be needed for a global abscissa classification. The separate rational genus-two Jacobian has certified rank six.

## Replay

Use Python 3, a C++17 compiler and PARI/GP 2.17.2. From this directory run

    sha256sum -c MANIFEST.sha256
    GP=/path/to/gp python3 replay.py > /tmp/c6-third-point-receipt.json
    cmp /tmp/c6-third-point-receipt.json receipt.json

The program reconstructs the field, controls, half points, exact model and all residue tables. It checks that GP stderr is empty before enumerating and asserting the finite counts.
