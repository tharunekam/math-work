# Rational rotations: exact valuation obstruction and a failed pinned-circle balancing test

Author/reviewer: w32 / pr_audit.
Date: 2026-12-04.
Status: the valuation statements are ordinary proofs independently checked by claim_audit. The enumerations are finite exact diagnostics only. No Lean verification or root solution is asserted.

## 1. Rotation and exact trace valuation

Let
  epsilon=(3+4i)/5=(2+i)/(2-i),
  tau_t=epsilon^t+epsilon^(-t),  t>=1.

These traces are rational. In Z[i], let pi=2+i. The pi-adic valuation of a rational number equals its ordinary 5-adic valuation. Since pi and its conjugate are nonassociate primes,
  v_pi(epsilon)=1,
  v_pi(epsilon^(-1))=-1.
The two terms defining tau_t therefore have unequal valuations t and -t. The smaller one determines the valuation of their sum, giving
  v_5(tau_t)=-t.                                      (1)

In particular epsilon has infinite order.

## 2. A common valuation class forces many distances

Let C be a finite set of r positive rational radii, all with v_5(c)=j. Use adjacent exponent blocks of length L>=1:
  A={c epsilon^i:c in C,0<=i<L},
  B={c epsilon^k:c in C,L<=k<2L}.
They are disjoint and each has n=rL points.

For any two radii c,d in C and any positive exponent difference t,
  z=c^2+d^2-cd tau_t
is the squared distance. The first two terms have valuations at least 2j, whereas by (1) the last term has valuation 2j-t. Hence
  v_5(z)=2j-t.                                        (2)

Thus palettes for different t are disjoint inside this radius class.

Fix one c in C. For any fixed t, the map
  d -> d^2-c tau_t d+c^2
has fibers of cardinality at most two, since it is a nonconstant quadratic polynomial. It therefore supplies at least r/2 squared distances.

Every t=1,...,2L-1 is available in the two adjacent blocks. By (2),
  |Delta(A,B)| >= (2L-1)r/2 >= n/2.                   (3)

If C occupies q distinct 5-adic valuation classes, choosing a largest class immediately gives the weaker but unconditional estimate n/(2q).

## 3. A local valuation-complexity criterion

A stronger useful version controls valuations separately in each real dyadic radius band. Suppose each interval [2^h,2^(h+1)) contains radii from at most q distinct 5-adic valuation classes.

Put delta=|1-epsilon|>0 and
  K=1+ceil(log_2(8/delta)).
Then
  |Delta(A,B)| >= n/(2qK).                            (4)

Proof. At least L of the differences t=1,...,2L-1 have |1-epsilon^t|>=delta/2: use t=1, then one member of each pair (2,3),(4,5),...,(2L-2,2L-1), by the triangle inequality.

In a real dyadic band with r_h radii, choose a largest valuation class, containing at least r_h/q points. Apply the fixed-radius quadratic argument only to those good exponents. Equation (2) makes their palettes disjoint, so this band gives at least L r_h/(2q) distances.

All these distances lie in [delta 2^h/2,4*2^h), using
  |c-d epsilon^t|^2=(c-d)^2+cd|1-epsilon^t|^2.
Each positive distance belongs to at most K such intervals. Sum over the finitely many occupied real bands to obtain (4).

Thus a bounded number of 5-adic valuation classes in each real radius annulus forces a linear number of actual distances. A putative improvement within this family must pack growing valuation complexity into its populated real annuli; spreading the valuation classes over widely separated real scales does not evade (4).

## 4. Why the fixed algebraic-unit proof cannot simply be copied

The traces are rational, so equality at a fixed t need not recover the unordered radii. There are also arbitrarily large pinned collisions within a bounded real radius band.

Indeed, whenever tau_t>0,
  |1-tau_t epsilon^t|=1,
because
  1-(epsilon^t+epsilon^(-t))epsilon^t=-epsilon^(2t).

Thus choosing the radii tau_t in [1,2) puts many points on the circle of radius one about the pin at 1. By (1), these radii all have different 5-adic valuations and therefore escape the bounded-q hypothesis of section 3.

This is a real collision mechanism. It is not yet a balanced few-distance construction, since completing both colors as Cartesian radial/exponent grids introduces all their other cross pairings.

## 5. Exact finite test of that balancing attempt

For each tested L define
  C_L={1} union {tau_t:1<=t<=2L-1 and 1<=tau_t<2},
and use the two adjacent blocks above.

All arithmetic was performed exactly with BigInt integer numerators and powers-of-five denominators. The trace recurrence was evaluated as the real part of (3+4i)^t divided by 5^t. Squared-distance values were normalized by removing exact factors of five, with no floating-point comparison or hashing approximation.

Results:

| L | r | n=rL | Possible labels (t, unordered radii) | Actual distinct squared distances |
|---|---:|---:|---:|---:|
| 4 | 4 | 16 | 70 | 66 |
| 8 | 6 | 48 | 315 | 298 |
| 16 | 11 | 176 | 2046 | 1977 |
| 32 | 23 | 736 | 17388 | 17041 |
| 64 | 43 | 2752 | 120142 | 118830 |

At L=64, the prescribed pin has 42 identities of the form above, and the maximum label multiplicity is 42. Nevertheless almost all complete-grid labels remain distinct.

A second exact check compared each value with its formal Laurent polynomial in epsilon. At L=16,32,64, the number of distinct formal polynomials exactly matched the numerical palette cardinality, and no distinct formal polynomials evaluated to the same rational value. This suggested the separate rational-denominator obstruction proved in the companion trace-radius note.

Reproducible standalone JavaScript:
  blob 5c7dd968630c70a09b128177ec68a9d366a7a514
Suggested path:
  audit/rational-rotation-trace-grid-diagnostic.js

Complete output receipt:
  blob 6e8ac3d533b90a1515152475ee20ba6bdc5d85a2
Suggested path:
  audit/rational-rotation-trace-grid-diagnostic.json

These finite counts are diagnostic evidence. They do not themselves prove an asymptotic lower bound for this or any other radius family.

## 6. A separate prime-root extension

The prime-root character argument also applies to a nonintegral base rotation for exponent differences not divisible by the adjoined prime. At such a difference, the nontrivial characters themselves imply trace irrationality; the algebraic-unit hypothesis is not needed there.

For this particular epsilon, adjoining a prime ell-th root is irreducible over Q(i) for every prime ell: a hypothetical ell-th power in Q(i) would make the pi-adic valuation of epsilon divisible by ell, contrary to v_pi(epsilon)=1. For odd ell, the cyclotomic degree argument and character separation give the same linear adjacent-block bound as in the prime-root companion note.

The present section does not extend the fixed-base common-valuation estimate to arbitrary rational radii. That remaining question is distinct from adjoining roots of the base rotation.
