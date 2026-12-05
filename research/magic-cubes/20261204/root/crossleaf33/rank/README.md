# Six third independent directions on the checkpoint 32 twists

We normalized each of the 56 signed cube classes at checkpoint 32 to the positive cube-free integer E and searched the projective cubic X³+Y³=E Z³. We use primitive integer coordinates with Z positive and identify (X,Y) with (Y,X). The full search for 1 ≤ Z ≤ 256 contains 156 points across those 56 curves. On six curves a bounded point is independent of both marked points from checkpoint 32.

| E | Lower bound for rational rank |
|---:|---:|
| 21691 | 3 |
| 36667 | 3 |
| 1147627 | 3 |
| 1423214 | 3 |
| 195474979 | 3 |
| 15952683829537 | 3 |

This table records independence of concrete generators relative to the previous checkpoint. In particular the archived Boyer calculation already proves rank four at 1147627. No literature-first rank assertion or rank upper bound follows.

## Completeness at the stated denominator bound

Write s=X+Y. Since X³+Y³>0, one has s>0, s divides EZ³, and
3(X−Y)²=4EZ³/s−s². Consequently s³≤4EZ³. Enumerating every positive divisor up to that bound, testing the square and parity, and removing nonprimitive triples recovers all possibilities. The audit instead tests the quadratic with sum s and product (s³−EZ³)/(3s), using an independent divisor implementation.

## How each independence witness works

The Weierstrass form is v²=u³−432E², with u=12EZ/(X+Y) and v=36E(X−Y)/(X+Y). None of these six curves has a rational point of order two, since 432E² is not a rational cube. Thus every rational torsion point is twice a rational torsion point. For each nonempty subset of the proposed three generators, points.json supplies a good prime at which its sum is outside the doubling image. This excludes an integer relation modulo torsion: divide the coefficients by their common power of two in the torsion-free quotient; reducing a putative relation modulo two gives one of the seven prohibited subsets.

The generator enumerates all doubles in each finite elliptic group it uses. The independent audit adds the specified points over the rationals, reduces the result, and rules out every possible finite halving x-coordinate using the duplication quartic. It rechecks all 42 nondivisibility witnesses and independently re-enumerates all bounded points. These computations concern generators for the cube-grid search. The existence of the full square remains open.

Run from this directory with Python and SymPy:

```sh
python points.py 256 > reproduced-points.json
cmp points.json reproduced-points.json
python audit.py
```
