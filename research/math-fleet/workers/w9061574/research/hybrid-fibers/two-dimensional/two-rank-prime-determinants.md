# Two full affine families of determinant 2, 5 or 7

For any two primitive integral forms whose coefficient determinant has absolute value 2, 5 or 7, two scalar prime-divisor families using p≤90,000,000 cannot cover the Erdős 203 exponent plane, even with one arbitrary exceptional point per odd prime and a singleton modulo 4. This includes compatible lifts of all the ordinary odd-power and Sophie Germain exceptions.

Write r=|det|. Over F_r the two forms differ by a nonzero scalar multiple. Over the integers the image of the exponent lattice under the pair of forms has index r, so that single compatibility condition modulo r characterizes the whole image. In particular if one scalar u is chosen first, the other scalar t may be chosen arbitrarily in the one required residue modulo r. Equivalently, use the integral adjugate matrix to check that its product with (t,u) is divisible by r in both entries. It then supplies integral exponent coordinates. All finite conditions are periodic and can be lifted to positive exponents.

Give the first scalar a choice of missing residue in *every* prescribed class modulo r, and give the other some unrestricted missing scalar residue. Either orientation of the two forms is tested. Both scalars are further conditioned to avoid the exceptional points assigned to them, by the same method as in `two-rank-plane-hybrid.md`. For the first scalar the additional cost of prescribing its residue mod r is a factor r whenever r divides a row period, and one otherwise. For odd r the second scalar always handles the exception mod r, so that the first scalar never faces contradictory restrictions. If r=2 the first scalar may also take responsibility for the Sophie exception. After fixing parity, excluding a single mod-4 class costs at most a factor two when 4 divides the period and costs one otherwise. These bounds hold for every choice of the prescribed common residue and all prime-row intercepts.

The projective directions coincide modulo r and differ modulo every other prime in the projection. When the projection contains r² they must differ modulo r². The checker enumerates all admissible unordered pairs and checks whether at least one of their two orientations has a designation of the exceptional moduli with both scalar scores strictly below one. The remaining first-level pairs are refined at modulus 11, with the option of individually assigning its exceptional point and designating all primes ≥13 to one scalar. Units are rounded upwards.

| Absolute determinant | Coarse pairs | Unresolved coarse pairs | Mod-11 refinements | Unresolved after refinement |
| --- | ---: | ---: | ---: | ---: |
| 2 | 2,177,280 | 4,055 | 535,260 | 0 |
| 5 | 1,741,824 | 21 | 2,772 | 0 |
| 7 | 1,244,160 | 0 | 0 | 0 |

```bash
node two_rank_prime_determinants.mjs
```

The entries proved here concern exactly the three stated determinant magnitudes. Determinant 1 is covered in the preceding worker theorem. An unrestricted affine family need not belong to two fixed scalar forms.
