# Ten-term circular progressions at nine distances

Let q have modulus one. Consider either the ten pins 1,q,…,q^9 when q has order at least nineteen or infinite, or the ten pins ±1,±q,…,±q^4 when q² has order at least nine or infinite. In any set with at most nine positive distances and at least nineteen sites containing such a configuration, the entire board is a regular 19-gon or a regular 18-gon with its center. Every one of these boards has at least two rare lengths.

Put t=q+q^(-1), and T_0=2, T_1=t, T_(j+2)=t T_(j+1)−T_j. In the first case the nine distinct old squared lengths are 2−T_j for 1≤j≤9. In the second case they are 4 and 2±T_j for 1≤j≤4. The order hypotheses ensure exactly nine in each case; any coincidence would give a relation q^k=1 with 1≤k≤18 in the first, or q^(2k)=1 with 1≤k≤8 in the second.

For an observer y distinct from all ten pins write s_j=|y−q^j|², c=1+|y|². Then d=2−t is nonzero and C=s_0+s_2−ts_1=d c. The sequence of squared spokes satisfies

    s_(j+3)=s_j+(t+1)(s_(j+2)−s_(j+1)).

Its other five spokes in the antipodal case are 2c−s_j. For each of the 729 assignments at the first three pins, put U=C−d s_0 and V=C−d s_1. Since c−s_0=2 Re(y) and c−s_1=2 Re(y conjugate(q)), the primary constraint is

    (4−t²)d(C−d)=U²+V²−t UV.

A word determines at most one physical observer at fixed q by three noncollinear circle equations. The program takes the squarefree part of the primary polynomial over Q, removes irreducibles for explicitly excluded root orders, and intersects its roots with the allowed labels for all remaining spokes using exact polynomial gcd. A zero primary polynomial starts unrestricted. The output proves there is no generic exterior observer. The remaining support of each word equals the minimal polynomial of 2cos(2πj/N) with gcd(j,N)=1 at one of the following orders.

* For ten consecutive powers of q, at order 19 there are exactly nine possible external words. The remaining nine vertices of the regular 19-gon realize nine different words and fill the entire list. At orders 24,30,36,42,48,54 there is just one word, corresponding to the center. Other orders admit no external word.
* For five consecutive powers together with their negatives, the only possible orders of q are 9,18 and 24. At orders 9 or 18 the pins sit on a regular 18-gon. The other eight vertices and its center all have their spokes among the nine old lengths and occupy the nine surviving words. At order 24 only the center remains.

This argument checks the recurrence on all ten pinned spokes and uses the three-spoke uniqueness to exhaust the plane. The real cyclotomic polynomials are constructed from the elementary identities for the sums of cosines at primitive roots by dividing out each proper divisor order, with exact quotient checks. Reproduce with `node ten-circular-progressions.cjs`.
