# Independent ordinary review of the support-gap obstruction

Reviewed file: `dyadic-positive-v2/support-gap-obstruction.md`. SHA-256 of the reviewed bytes: `0df62bd61f01bdb93dc1689bc1cdcb2551b2fd8e55f798d814156dc0fe86c849`.

**Verdict.** The real-coefficient lemma and its application to strict denominator-three plateau polynomial identities follow under the stated hypotheses. The proof permits signed input weights and missing interior dyadic positions. It requires the constant term and the three indicated nonconstant input weights to be nonzero. No Lean run or official checker was involved.

Write S_i for the coefficient of degree i. The nonnegativity of B(x) on the nonnegative real axis, the condition S_0 ≥ 0 and continuity prevent S from entering (−1,0). Thus S_m > 0. The first positive exponent of S is s, with B_s = (2S_0+1)S_s > 0. Since s < m, let h be the largest exponent strictly between 0 and m for which S_h is nonzero. The second-largest exponent of B is exactly m+h. Its coefficient is 2S_m S_h and two non-top factors only reach degree 2h < m+h. Hence g = m−h < m. All degrees used to eliminate the upper gap exceed m, where the linear summand vanishes. For i > m−2g with 0 < i < m, no non-top product can occur at m+i, so S_i = B_(m+i)/(2S_m) ≥ 0.

Consider i+j = m+s. The pair involving m contributes 2S_m S_s > 0. For every other pair with nonzero coefficients, if i ≤ m−2g then j ≥ 2g+s > m−g = h, in contradiction with j < m and the definition of h. Interchanging the indices excludes the same possibility for j. Both factors in every remaining nonzero product are nonnegative. The argument permits negative coefficients of S outside this range.

For the plateau application, the signed-digit telescoping identity gives [X^j]R² = −8E_j for 0 < j < 2d, and the unsigned group is [X^j]5(S²+S). A nonzero signed group has the same lowest nonzero decimal place as its unsigned group. Its signed digit there belongs to ±1 through ±9, which higher places cannot cancel modulo 10 after removing the common power of 10. This verifies the support correspondence independently of the signs of the input weights. The constant term of S can be oriented nonnegative by S ↦ −S−1 because the constant coefficient of S²+S is nonnegative.

The unique representation of 3d/2 by two input exponents is d+d/2 up to order, so its coefficient survives with either sign of either input weight. Every remaining pair below 2d reaches at most 5d/4. Degree 1 likewise survives from 0+1. Thus m=3d/4, s=1, g ≥ d/4 and 3g+s > m. At k=3 the unsigned coefficient of degree 7 must be positive. No pair of elements of {0,1,2,4,8} sums to 7. For larger k the three distinct binary bits of 3d/4+1 give the same contradiction. At k=2 the tested degree 4 is available, so the proof stops there.

The observation about the enlarged support concerns *available* pair sums. The set {0,1,2,3,4,8}+{0,1,2,3,4,8} contains every exponent from 0 through 12. Signed coefficients can still cancel at a degree with several representations. Filling the gaps does not establish an identity. The result makes no conclusion about integer squares with varying support at one fixed base or about the original infinitude question.

Signed, dyadic-plateau review agent, 2026-12-04 UTC.
