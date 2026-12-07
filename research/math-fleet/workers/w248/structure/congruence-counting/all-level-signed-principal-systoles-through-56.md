# All original signed principal systoles through length 56 above level 1340

Use the original four letters S,S⁻¹,T,T⁻¹ in SL₂(ℤ). The signed principal systole of n is the smallest integral word distance to a matrix W different from the integral identity with W≡I mod n. Shortest strings are literal based words, without quotienting by signs, inversion, rotations, or any other symmetry.

| First signed principal length | Number of moduli n≥1341 | Largest such n |
| ---: | ---: | ---: |
| 50 | 43 | 1658 |
| 52 | 360 | 2269 |
| 54 | 388 | 3098 |
| 55 | 3 | 1731 |
| 56 | 962 | 4287 |

The three odd cases are exactly 1413, 1495 and 1731. All remaining n≥1341 have signed principal systole at least 57. The complete 1,756-row file gives each exceptional modulus, its exact systole, and the total number of shortest signed strings for all its nonidentity principal matrices. Even lengths use the first change in the squared geodesic multiplicity, which counts precisely the ordered weighted midpoint pairs. The odd cases require asymmetric halves.

For the proof, take the first radius r where the original signed modular sphere differs from its integral sphere. Congruence is injective and preserves distances on the radius-(r−1) ball. A shortest principal word of length at most 2r−2 would split into two integral endpoints in that ball, so its length is at least 2r−1. At r a coinciding pair or a shortened endpoint gives a nontrivial principal word of length at most 2r. The total number of literal geodesic words at radius r in the quotient can only decrease under reduction. It decreases precisely when some integral geodesic of length r meets a strictly shorter endpoint, which happens precisely when the first principal length is 2r−1. Otherwise that length is 2r and all the radius-r collisions are between endpoints of equal length. This determines the table from the original signed layer moments through 28.

For an odd shortest length 2r−1, split each literal word after r letters. The two integral endpoints A,B, from the prefix and the inverse of the suffix, have respective signed heights r,r−1 and reduce to the same signed modular matrix. Conversely each such pair contributes exactly w(A)w(B) words ending at W=A B⁻¹. The asymmetric split already specifies which half has greater length. For each of the three odd levels the verifier retrieves all integral midpoint representatives, groups every contribution by the four actual entries of W and independently checks its signed integral word length and word count. It also checks that Σw(A) over the lost longer endpoints is the first-moment decline obtained from the layer calculation.

| n | Shortened length-28 words | Ordered asymmetric midpoint pairs | Distinct signed integral relators | Based length-55 relator strings |
| ---: | ---: | ---: | ---: | ---: |
| 1413 | 155,520 | 536 | 244 | 24,330,240 |
| 1495 | 246,272 | 300 | 130 | 86,507,520 |
| 1731 | 289,280 | 536 | 244 | 86,507,520 |

Run `node verify-first-signed-relations-through-56.mjs` to reproduce the table and the individual odd-case multiplicity distributions. The integral class census and the unquotiented word-count formula are linked by the exact signed matrices throughout.
