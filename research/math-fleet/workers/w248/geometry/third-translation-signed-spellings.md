# Signed literal spelling counts for the rational third

For the explicit sequence nⱼ=(Bʲ)₁₁+(Bʲ)₂₁, kⱼ=(nⱼ−1)/3 in third-translation-near-geodesics.md, the 6j−2 distinguished signed integral representatives of +T^kⱼ have **exactly (15j−7)2^(4j) signed geodesic spellings between them** at integral length 16j+1, for every j≥2. Every spelling reduces to the named original signed element. The same count holds for −T^kⱼ after changing a central sign. In the projective three-letter alphabet these same distinguished integral endpoints have exactly 16j−10 spellings. The two conventions count strings of generator symbols.

For j=3,4,5,6 these are all minimizing integral lifts and the finite group distance is exactly 16j+1. Thus the counts here are also the complete genuine finite geodesic counts at the prescribed signed targets. At j=2 the true distance 31 is smaller than the 33-letter construction; the two exceptional minimizing integral matrices have 128 positive-sign spellings apiece. The following counts per sign refer to the single selected finite matrix, not the sum over both signs.

| j | nⱼ | positive signed target | distance | shortest signed strings | shortest projective strings |
| --- | --- | --- | --- | --- | --- |
| 1 | 13 | T⁴ | 4 | 1 | 1 |
| 2 | 142 | T⁴⁷ | 31 | 256 | 2 |
| 3 | 1549 | T⁵¹⁶ | 49 | 155648 | 38 |
| 4 | 16897 | T⁵⁶³² | 65 | 3473408 | 54 |
| 5 | 184318 | T⁶¹⁴³⁹ | 81 | 71303168 | 70 |
| 6 | 2010601 | T⁶⁷⁰²⁰⁰ | 97 | 1392508928 | 86 |

## Symbolic calculation from the integral two-endpoint recurrence

Use the exact native-hexagon positive-core word-count recurrence at 46cec5ce588a4ae0f9731cfcc1bde2df5cd94449 (signed-integral-word-counts.mjs and its proof). Give a rotation weight u. At u=1 the recurrence counts projective strings; at u=2 it counts all allowed signed choices across the two integral sign lifts. Each individual sign gets precisely half at u=2 because there is a rotation and toggling its first sign exchanges the two lifts. Start the two weights at (1,u) in the left chart zero or (u,1) in the left chart one. After an upper run the first endpoint is nearer, and after a lower run the second is nearer; before the first digit use the left chart as its nearer endpoint.

An upper run of length ≥2 sends (a,b) to (a,ua), and a lower such run sends it to (ub,b). Hence t≥1 nonunit upper/lower pairs send it to (u^(2t)a,u^(2t−1)a). An upper unit run when the second endpoint was nearer replaces b by u(a+b), otherwise by ua. A lower unit run when the first endpoint was nearer replaces a by u(a+b), otherwise by ub. At the end take the first or second coordinate according to the right chart. These are the full geodesic counts, allowing alternate canonical-chart strings when a unit digit introduces a second predecessor.

Put t=2j−1. In the following list '+' means a run of length ≥2; each parenthesized pair denotes one upper followed by one lower run. The multiplicities include the mirrored representatives under τ.

| Representatives | Left,right charts | Ordered runs | number of representatives | complete weight at endpoint |
| --- | --- | --- | --- | --- |
| regular r=0 | 0,1 | L+ (R+ L+)ᵗ R¹ L¹ | 2(j−1) | u^(4j)(u+1) |
| regular r=1 | 1,1 | R¹ L+ (R+ L+)ᵗ R¹ | 2(j−1) | u^(4j)(u+1)² |
| regular r=2 | 1,0 | L¹ R¹ L+ (R+ L+)ᵗ | 2(j−1) | u^(4j)(u+1) |
| boundary r=1 | 1,1 | (R+ L+)^(2j) R¹ | 2 | u^(4j+1)(u+1) |
| boundary r=2 | 1,0 | L¹ (R+ L+)^(2j) | 2 | u^(4j+1) |

The listed pattern is for one orientation in each mirrored pair. The other orientation has the same number of shortest strings by the marking-preserving anti-involution τ. For example in the first row the initial lower digit gives (u²,u). The t pairs give (u^(2t+2),u^(2t+1)), then the upper unit digit gives b=u^(2t+2)(u+1) and the last lower unit digit leaves that coordinate unchanged. Applying the same two update rules in the other rows gives the stated weights. At u=1 their weighted sum is 16j−10; at u=2, dividing by two, it is (15j−7)2^(4j).

The exhaustive finite integral lists in 06f0acc9dffd9a4f21421881a273e6d6e4ac52c9 guarantee that for j=3 through 6 any finite geodesic projects to one of the distinguished integral signed representatives. The signed and projective sums then follow by splitting literal strings according to their actual integral product. The counts at j=2 use the two swapped diagonal witnesses in that same receipt. The j=1 positive target has the unique literal string TTTT.
