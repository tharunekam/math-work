# Independent review of the symmetric Picard pair and constant covers

This reviews `w14_pair_picard/opposite_pair.md`. It closes the generic
symmetric strip in its specified rational-cover and canonical constant-cover
scopes; it leaves isolated numerical specializations and other source rows
open. It is not an official Lean proof of the full cube-grid problem.

The root implementation `picard_pair_audit.py` imports none of the producer's
code. It independently obtains the degree17 polynomial g from the rational
opposite gap, computes map degrees6,6,8 and Gram matrix [[6,-2],[-2,6]],
and checks the good specialization at5. Its Cartier multiplicities are
computed as nullities of sufficiently high matrix powers, rather than the
producer's characteristic-polynomial factorization. The full p13 result
is [[0,0],[0,2]], giving rank at most two. The geometric map interpretation
of the heights supplies independence. Twice the full degree pairing is
integral, so determinant128 leaves only possible divisibility at2. Half
of either basis vector has nonintegral degree; a half of their sum is
excluded by its nonzero two-torsion reduction in a group of order6 at5.
This accounts for all index-two classes, and proves saturation.

The use of ordinary reduction is justified at the isogeny-factor level:
r independent rational homomorphisms from the source Jacobian give an
elliptic quotient to the rth power. Its integral Frobenius polynomial
divides that of the Jacobian. Modulo an ordinary prime, the nonzero root
is the elliptic trace, so its Cartier multiplicity bounds r. This avoids
assuming that each reduced individual map is separable.

For the two off-diagonal cubic twists, the independent script verifies
the joint branch-discriminant support {2,3,5,7,11,17,19,37}. Outside that
set and primes2,3 the cyclic cover has good reduction, whereas a new
cubic-twist prime would act without invariants on the target's Tate
module. An elliptic quotient is impossible there. For all 6561 classes
on that support, freshly constructed Cartier matrices at the ten stated
primes leave only kappa=2 in the first twist and no second-twist class.
All successive class counts match. Negative kappa need no extra class
since -1 itself is a rational cube.

Vanishing over Q implies vanishing over Q(omega) after tensoring with Q:
the CM operator 1+2omega injects the conjugation-anti-invariant part into
the invariant part, up to isogeny. The two cubic deck characters account
for the two off-diagonal twists. Thus for an actual point over the cubic
extension, its deck difference is torsion. At a root t^2=5 the original
opposite curve has good reduction and the extension is totally ramified.
The deck difference reduces to zero, and a characteristic-zero formal
group has no nonzero torsion. This proves integral point descent, not
merely equality of rationalized ranks. For kappa=2, the fixed direct gap
4kappa is a rational cube, so a positive rational row would contradict
the exponent-three Fermat theorem.

The independent support calculation also gives N=66, s_ram=66,
s_unram=4 and H(A/D)=30. The three comparison maps S-rho^j R have
total degree three times deg S+deg R. Outside the branch/bad set and
the allowed exceptional places, a zero has order divisible by3; its
ramification contribution is at least two-thirds of that order.
Riemann--Hurwitz therefore gives height caps789 and816 for respectively
two and five exceptional base places. The height Gram is three times
the degree Gram, whose lower eigenvalue is12, yielding norms at most65
and68. The zero radicand and constant comparison maps are treated in
the source proof, and do not invalidate the bound.

Root separately replayed the producer's independent native-PARI formal
series checker, which is distinct from the Python modular branch-table
producer. All216 nonunit signed pairs and648 first derivatives passed,
with maximum prime523. The coefficient set is exhausted exactly. The
root controller checked the table and checker hashes, exit0 and complete
stdout. This is recorded in `picard_pair_review_receipts.json`.

A simple zero of the primitive Gauss reduction gives the sum of signed
characteristic-zero orders in its residue disk, not necessarily one
individual simple lift. Three disjoint order-one disks suffice to force
at least three noncubic branch places, excluding a rational radical
parameterization. On a canonical cubic cover, any one off-f disk
contradicts the exact Kummer cube condition. This is the corrected
specialization argument used throughout the archive. Unit lattice
vectors either repeat old entries or have the wrong common sign at a
positive specialization. Hence no new positive column exists in the
claimed generic construction, without a lattice-height restriction.
