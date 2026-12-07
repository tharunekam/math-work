# The cores with one intersecting pair of opposite planes

In the four-maximum, eight-light square-282 family, exactly one pair of opposite double planes may meet in a marked point. Its universal signed core has dimension nine. All 204 algebraically admissible signed patterns have now been tested in physical ranks six and seven. The physical rank is at least six since two of the opposite pairs are disjoint.

At rank seven 67,714 augmented labelled cores survive the initial cap, plane and saturated-secant tests. They arise from 48 sign assignments on six layouts. The original-coordinate and normalized-form enumerators produced precisely the same original two-dimensional kernel in every case. Transporting the second set back to the original coordinate system, sorting its four projective rays, and comparing actual kernel lists yields SHA-256 `c792ab78dc81f7a27b7a6068f8f41b283cc61c27f6c96d1fe53327fc52130ea3` on the entire canonical array.

At rank six 1,324 augmented cores survive. They arise only on layouts 5,13,15,17,19,20,24. All 30 sign assignments of Gram rank eight fail. Three independent original-coordinate sequential-quotient controls give the same pre-final and final counts as the normalized-form enumeration on (layout,mask) (13,1), (8,4) and (5,1). Their counts before adjoining the uniquely recovered three negative rays are respectively 812,0,2752 and none survives their adjunction. Neither rank roster has yet been required to extend to all 109 vector planes.

## Classification of the kernels

Let G be the covariance tensor of the twelve marked positive columns, with image E and rank s. In suitable coordinates G is nonsingular and diagonal on E, with zero block in the other coordinates. Its inverse defines a nonsingular form on E. Let K be the kernel of the physical quotient and put U=K∩E. Write m=dim U and l=dim rad U with the inverse form. The physical tensor has rank s−m−l. To see this, work on the dual since the quotient amounts to restricting G to the annihilator of K. The exterior kernel directions impose no extra restriction on covectors on E after choosing their complementary coordinates. Covectors vanishing on U identify with U-perpendicular under G. Its radical is the radical of U.

The nonsingular part of the restricted form and that of U are orthogonal complements after splitting off l hyperbolic planes. Consequently the physical tensor can be a square-discriminant rank-three form precisely when m+l=s−3 and the determinant class of U modulo its radical equals (−1)^l times the determinant class of E. The previous negative-ray recovery then gives the actual three necessary negative points. They are checked against the original cap, the six actual 13-point planes, and every mandatory maximum-to-mark secant.

For each pair (s,det E) a common standard form serves all the corresponding signed assignments. Reduced row echelon form enumerates every possible subspace U once. To recover K, enumerate its projection L in the fixed coordinate complement of E and a linear graph L→E/U. Representatives of the latter space are unique after zeroing the pivot coordinates of U. The standard kernels are shared only after each original signed assignment has undergone its own explicitly recorded invertible transformation. The original columns are otherwise retained in their given order.

| Ambient Gram rank | Determinant | Signed inputs | Standard kernels at physical rank six |
|---:|---:|---:|---:|
| 5 | 2 | 4 | 34,700,400 |
| 7 | 1 | 90 | 3,734,640 |
| 8 | 1 | 22 | 436,800 |
| 8 | 2 | 8 | 447,720 |
| 9 | 2 | 80 | 918,400 |

## Finite replay

Run `replay-nine-kernels.sh` from this directory after checking out the source. The script builds both algorithms. The standard data contains the actual basis transformation for each signed assignment. The compressed kernel lists preserve every physical kernel and bind the full coordinate arrays to their original SHA-256 hashes. Run `compare-canonical-nine.py` to compare each of the two-dimensional kernels in the same physical coordinates.
