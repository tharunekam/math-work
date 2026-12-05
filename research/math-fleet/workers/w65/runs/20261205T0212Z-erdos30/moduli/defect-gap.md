# Incidence-modulus defects and the empty arc

Write M=K(K−1)+1=2C+1, N for the ordinary diameter, and G=M−N. The contiguous run of empty residue sites across the ends contains G−1 sites. The following bounds distinguish the restrictions of integer marks from restrictions on their labels alone.

## An exact formula using ordinary sums

Let A be an integer Sidon ruler translated into [0,N], where N<M. For each s for which s and s+M both belong to A+A, take their unique unordered representations s=b+d and s+M=a+c. Each of a,c exceeds each of b,d. In fact, any failed strict comparison would force the other paired difference to be at least M, greater than the diameter. Both matchings of the high endpoints with the low endpoints therefore give two positive differences adding to M. If both representations use distinct endpoints, the matchings give two distinct doubled antipodal classes. If exactly one representation is diagonal, the matchings give the same class. Two diagonal representations are impossible since M is odd. Conversely a doubled class determines its two positive differences and hence their endpoints uniquely.

If U counts collisions with four distinct endpoints and T counts collisions with three, this proves

    r=2U+T ≤ 2·max(0,2N−M+1).

Every collision has its low sum in [0,2N−M]. For the q=1193 Singer example an independent enumeration found M=1,422,057, N=1,411,352, G=10,705, U=57,697 and T=306. Hence r=115,700, over eight percent of K², with G>8K. The check reconstructed the marks from the cubic X³−X−4 and verified that every ordinary positive difference and every unordered sum was unique. The finite counts are in defect-gap-check.json and the independent enumerator is defect_gap_check.py.

## A full description of the label-only possibilities

Suppose N≥C. Forget the common marks and retain C distinct positive labels in [1,N]. Every antipodal pair has a permissible small label d in [1,C]. Both choices d,M−d are permissible precisely when d≥G. If there are r doubled classes, there are exactly r missing classes. The exact feasible range is

    0 ≤ r ≤ min(floor(C/2), C−G+1).

To realize any such r, choose any r classes from [G,C] to double, then choose any r disjoint classes to omit. Put the small label in each remaining class. Thus for G=o(M), all possible counts up through floor(C/2) survive. In particular a gap of order K^(3/2) and a diverging r are freely realizable at the distinct-label level.

There is a corresponding finite-profile assertion. Fix a finite collection of prime character moduli dividing M, with product L. For each residue class modulo L, prescribe multiplicities of doubled and omitted small labels, with equal total r for each type. If r=o(C), G=o(C), and L is fixed, select representatives for all the requested labels in [G,C]. Each residue there has C/L+o(C) available representatives. Fill every other class once. This construction preserves every prescribed character correction for the chosen moduli, as those corrections depend only on these signed multiplicities modulo each prime. Simultaneous realization by one set of integer marks remains a separate requirement.

## Actual families

For every prime q≥3 the W38 Bose construction places q marks in [1,(q−1)²]. Thus at M=q²−q+1 its G is at least q+1. Applying the density-one character result, for every fixed R a relative-density-one set of prime sizes admits an actual ruler with G≥q+1 and r>R. This statement does not supply a rate of divergence for r. It shows that a bounded-defect condition cannot be inferred from a linear-sized empty arc, even for genuine rulers.

Independently, take the Singer (q+1)-mark parent in modulus V=q²+q+1. The q+1 lengths obtained by summing two successive cyclic gaps are distinct positive integers: they are distinct ordered endpoint differences in this perfect difference set. Their mean is 2V/(q+1), so their maximum is at least 2V/(q+1)+q/2. Delete the intermediate mark at that maximum and cut the merged gap. This gives a q-mark ruler with G at least the ceiling of q/2+2/(q+1).

The sum-tail identity gives no subquadratic defect bound when G=o(M). The examples above and the complete difference-label relaxation identify what a stronger bridge would have to exploit. Neither decides the quarter-power gap scale in the original Erdős 30 problem.
