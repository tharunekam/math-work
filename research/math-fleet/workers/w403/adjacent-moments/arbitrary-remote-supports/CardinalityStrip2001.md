# The additional all-height cardinality band through 2,001

Let \(m=|S|,\ n=|T|\) be odd cardinalities. The ordinary and exceptional factorial moments are **unequal at every exponent height** throughout the oriented band
\[
 \min(m,n)\le 2001<\max(m,n),\qquad
                 (n+2)/2<m<2(n+2).
\]
Both supports have distinct positive exponents. Arbitrary gaps are allowed and adjacency is not required. Thus every fixed odd pair with \(\min(m,n)\le2001\) has an effective height bound for possible collisions: the [previous 2,001-square census](../leading-term/Cardinality2001.md) and this new band exclude all pairs inside the [linear strip](LinearCardinalityStrip.md), while pairs outside the strip have no unbounded cell. The latter statement leaves their finite possibilities unresolved.

| Count | Result |
|---|---:|
| Eligible pairs with ordinary order over 2,001 | 167,667 |
| Eligible pairs with exceptional order over 2,001 | 166,667 |
| Cardinality pairs surviving both leading comparisons | 276 |
| Cases including minimum exponent and exponent-sum difference | 533 |
| Binary prefix nodes in the final replay | 290,061 |
| Largest frontier at one depth | 348 |
| Greatest exponent examined | 724 |
| Nonempty terminal frontiers | 0 |

The eligible figures apply after the two previously proved ordinary-order exclusions, \(m=1\bmod3\) and \(m=n+2\). The algorithms include every remaining cardinality pair in the displayed band, with \(m\le4005,\ n\le3999\). The work is attributable to the W403 lane continuing @kamijyojapan's registered adjacent-support reduction and the moment precedents of @RoaringRagnar, @YizhiJiao and @jknollm. The canonical modulo-three and equal-order references appear in the earlier square census.

### Two leading enumerations, followed by every binary tree

Both sides have the same minimum weight \(M=2^R\). For terminal order \(p\) the largest monomial times a reciprocal correction \(Q\) gives the whole moment. Since \(\sum_i w_i^{-1}<2/M\), the normalized elementary-symmetric expansion gives
\[
                  1+\frac1{pM}\le Q<\frac{pM}{pM-2}.
\]
The lower bound uses the mandatory minimum, and the upper bound follows from \(i!\,p^{\underline i}\ge p^i\). The two factorial leading monomials differ by a power of two \(2^d\) multiplying \(m!/((n+2)!/2)\), where \(d=\sum S-\sum T\). They must agree after these corrections. The correction is strictly less than \(M/(M-1)\), which bounds the power and the minimum search at each pair.

The first implementation enumerates ordinary orders first. It prefilters only with directed 90-bit factorial heads at the loosest \(M=2\) and checks each retained comparison and minimum with full integers. No factorial is rounded inward. The second enumerates exceptional orders first, tries five exponent-sum shifts using full factorials, and independently applies the [four-term leading bound](../leading-term/fixed_cardinality_301.cjs). Both produce precisely the same 533 cases.

For each case, the established [large-order binary verifier](../leading-term/large_order_prefix.cjs) extends every admissible prefix at each next bit, using exact low residues and outward enclosures of the reciprocal sums. The two leading factorial products are scaled by one common dyadic power with independent downward and upward rounding at \(H+128\) bits. Each row records its successful precision parameter \(H\), final node count, actual last exponent, greatest frontier and zero survivors. In exploration 523 rows closed at \(H=140\), nine more at \(H=700\); the final row closed at \(H=2400\), with last actual exponent 724. The public replay starts every case at its root and requires an empty terminal frontier; it throws on any uncovered case.

The fixed-pair bound outside the strip is
\[
 (m+n)^{\lceil(m+n)/2\rceil}(2^m+2^n-1)
 \left\lceil\log_2\left(\sum_i\binom mi i!+\sum_i\binom ni(3)_i\right)\right\rceil .
\]
Its dependence on the large cardinality remains. Neither registered residual is proved for arbitrary cardinalities. [Reproducible verifier](verify-cardinality-strip-2001.cjs) · [All 533 rows](cardinality-strip-2001-check.json)
