# All shortest signed words for opposite terminal separations through 50

There are eight possible levels n≥1341 with an opposite terminal gap at most 50. For every one, the table gives the number of literal shortest strings to the positive translation joining its two actual negative split matrices. The negative central mate has exactly the same count. The last row gives the independently established additional gap at distance 52.

| n | Translation exponent | Distance | Distinct integral lifts per sign | Projective shortest strings | Signed shortest strings per sign |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,434 | 96 | 50 | 58 | 600 | 3,462,144 |
| 1,663 | 100 | 50 | 4 | 24 | 98,304 |
| 1,676 | 100 | 50 | 4 | 16 | 18,432 |
| 1,713 | 102 | 50 | 2 | 12 | 196,608 |
| 1,805 | 102 | 49 | 2 | 12 | 49,152 |
| 1,822 | 102 | 50 | 2 | 16 | 55,296 |
| 1,957 | 102 | 50 | 2 | 40 | 811,008 |
| 2,034 | 102 | 50 | 2 | 24 | 294,912 |
| 1,922 | 102 | 52 | 37 | 1,432 | 22,258,176 |

An absolute translation exponent in this table is larger than its true finite distance. Consequently no entirely translational integral word realizes the finite geodesic. Split any projective shortest string at its midpoint, partition the integral halfword representatives by their primitive bottom rows, and require equal rows up to sign modulo n. Distinct sign-normalized integral rows are necessary, since equal rows would make the integral relative product a pure translation of length at least the displayed exponent. The balanced census covers both orientations. Form the actual integral relative product, normalize its central sign, and invert it if necessary to select the positive exponent. Deduplicate by all four exact entries. Every computed lift reduces to the intended physical signed residue.

A shortest spelling of each integral lift has the finite distance as its integral length. A shorter integral spelling would shorten the finite path, while the midpoint construction gives a spelling of the recorded length. The signed integral recurrence counts all original S,S⁻¹,T,T⁻¹ strings of that length. Every string belongs to precisely one integral lift. Since a rotation appears, changing the sign of its first rotation is a bijection between the strings to a lift and those to its negative. The packet records an explicit literal word, all four entries, the signed multiplicity and the projective multiplicity for every lift.

At n=1434 there are 58 genuinely distinct integral products, with 3,462,144 shortest signed strings per central sign. At n=1922 there are 37 products and 22,258,176 signed strings per central sign. The two products and 49,152 signed strings at n=1805 also agree with the earlier independent single-level calculation.

Run `node verify-all-shortest-opposite-gap-words.mjs` to regenerate the complete lift lists, literal witnesses and all multiplicities.
