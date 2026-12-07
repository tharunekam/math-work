# The universal opposite-split distance 49 is sharp

At n=1805 the two original signed terminal splits are −T^51 and −T^(−51). Both have distance 52; their positive lifts have distance 51. Their projective right distance is exactly d_Q(T^102)=49. Together with signed-spectrum-1511-and-unconditional-opposite-separation.md this determines the best possible unconditional lower bound, over all n≥1341, for the distance between opposite terminal splits. The longer separation in opposite-terminal-splits-through-50.md uses the additional hypothesis of a potential terminal-rank failure at small population.

The complete original sphere sequence at level 1805 visits 5,629,867,200 signed matrices, has its unique maximum 975,714,386 at radius 42 and ends at radius 52. The last four ranks are 19,112, 6,362, 1,828 and 198. The signed translation circle contributes 1,366 at radius 51 and 194 at radius 52. The 194 are 96 positive and 98 negative translations. The four other terminal matrices are [902,901;903,902], [902,904;902,902], [903,901;903,903] and [903,904;902,903]. Thus every terminal matrix also satisfies the primitive hyperplane condition a−d=0 modulo 1805.

There are exactly two signed integral matrices of length 49 reducing to positive T^102. Each integral matrix has six shortest projective strings and 24,576 shortest signed strings for its chosen sign. Hence the marked finite-group endpoint has **49,152 literal shortest signed strings**. The same count holds for each central sign and each inverse exponent. The projective endpoint has twelve shortest strings.

| Integral matrix in row-major order | Projective strings | Signed strings for one sign |
|---|---:|---:|
| -166059, 36202, 380855, -83029 | 6 | 24576 |
| -83029, 36202, 380855, -166059 | 6 | 24576 |

For completeness, split every minimum word at its midpoint into two halves of lengths 24 and 25 in either order. Equal integral bottom rows up to sign would give a pure translation, whose integral projective length would be at least 102. The radius-25 complete congruence scan returns four admissible midpoint pairs over all orientations. Normalize their products by inverse and central sign to obtain the two matrices. A shortest integral spelling of either reduces to a shortest finite spelling. Conversely every finite shortest string has an integral product of length exactly 49 and enters that list. The signed and projective string recursions count the distinct strings for each exact integral product. A literal 49-letter witness is given for each one in actual-shortest-gap-words-at-1805.json.

Run `node primitive-phase-row-traversal.cjs 1805` to regenerate the complete finite spectrum. Run `node verify-sharp-opposite-49-at-1805.mjs` for both integral products, their literal shortest witnesses and their word counts.
