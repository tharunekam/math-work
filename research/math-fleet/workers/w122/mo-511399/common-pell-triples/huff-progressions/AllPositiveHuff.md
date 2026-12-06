# An exact Huff formulation and two positive-index exclusions

For a primitive positive model F(x)=(1+ax)(1+bx)(1+cx), 0<a<b<c, choose any finite list of positive solutions (x_i,y_i) with y_i>0. Let L be any positive common multiple of y_i/gcd(y_i,1+a x_i). On the generalized Huff curve k(αv²−1)=v(βk²−1) with

    α=c(b−a)/(aL)²,     β=−(c−b)/(aL²),

every k_i=L(1+a x_i)/y_i is a positive integer abscissa with a rational ordinate. The original origin x=0 gives k₀=L, strictly greater than all k_i. Different positive inputs give different k_i. In particular every six-input model gives a mixed-sign Huff presentation with at least seven distinct positive integer abscissas.

To prove the map, use Z=abc x+bc and Y=abc y on Y²=Z(Z−p)(Z−q), where p=c(b−a), q=b(c−a). Put T=(Z−p)/(aL)², W=Y/(aL)³. Then W²=T(T+α)(T+β). The inverse Huff coordinate is k=W/[T(T+β)]=L(1+a x)/y. The other affine Huff coordinate is v=−kT/α. The function (k/L)²=(1+ax)/[(1+bx)(1+cx)] is strictly decreasing for x≥0. Conversely the standard rational root transformation T=−αv/k, W=kT(T+β) proves the split model. On the right branch T>−β, for each k>0 the positive root of its quadratic in T is unique.

At fixed α=A/D, β=B/D in common primitive integers with A>0,B<0,D>0, the exact index condition is

    t²=(Bk²−D)²+4ADk².

Both signs of t give rational Huff ordinates. The finite factorization

    [B²k²+D(2A−B)]²−(Bt)²=4A(A−B)D²

determines every positive integer k, irrespective of its size. Enumerate the unordered positive factor pairs on the right, retain the parity and integer-square conditions, and verify the displayed t equation with integer arithmetic. The upper branch T has abscissa D(D−Bk²+t)/(2k²) after scaling the elliptic X-coordinate by D². On that integral monic root line the three roots are 0,−AD,−BD. After translation and removal of a common square, an eligible Huff origin O must be an abscissa of one of the integer labels, on the same right branch. Every smaller positive integer label gives another abscissa Z>O. If O=n/d is reduced, the smallest primitive integral chart slope is lcm_j(n−de_j)/d, giving a uniquely determined primitive coefficient triple. Testing whether Z−O is a positive integer multiple of this slope enumerates every choice permitted by the construction above. Each resulting cubic ordinate is checked by squaring. The scope here is the integral Huff indices on the right branch of the given presentation.

## Uniform finite reduction in the denominator

Fix A,B,k. The alternative identity

    [D+(2A−B)k²]²−t²=4A(A−B)k⁴

gives every positive denominator D from the positive factor pairs of the right hand side. In particular, for fixed A,B and any fixed upper bound on the least index, the associated Huff presentations form a finite effective set, without an initial bound on D. The two divisor formulas are independent inverse calculations, so their lists can be checked against one another.

For 1≤A≤32 and −32≤B≤−1 we searched all denominators D>0 with gcd(A,B,D)=1 and at least one positive index k≤96. Across 14,453,568 factor pairs the first enumeration returned 6,886,523 parameter rows; the largest denominator was 173945290753. Exactly 134,090 rows had at least two k≤96. For each of these the second enumeration computed all k≥1, matched every small index and associated square root from the inverse calculation, checked every possible integral Huff origin and every smaller named destination. The 19,811 rows with ≥3 small indices used 18,074,117 divisor pairs; the other 114,279 used 139,091,515 pairs. At most two target inputs occupy such a chart, over all parameter denominators and all index heights in this selected set. The seven primitive charts that actually attain two are 1,2,23 / 1,2,31 / 1,2,5 / 1,2,7 / 1,3,10 / 1,3,31 / 2,3,11. No larger multiplicity occurs.

One source, (A,B,D)=(13,−6,11975040), has exactly 23 integral positive Huff abscissas. The two smallest are 31,84 and the largest is 23760. The presence of many integer abscissas on a Huff presentation alone is consequently insufficient for the target. On the positive control (A,B,D)=(5,−3,53361) the full index list is 15,77,231. Taking k₀=231 gives the primitive coefficients (1,2,5), x=1,24 and y=6,385.

For any prospective six-input model one may clear the common root-shape factor by enlarging L, putting P=c(b−a)/g, Q=a(c−b)/g, g=gcd(c(b−a),a(c−b)), and taking g|(aL)². Then α=P/D, β=−Q/D with coprime P,Q. If both P,Q≤32, the foregoing exact calculation forces the second-smallest positive integer Huff abscissa of such a normalized presentation to exceed 96. This constraint applies to the full presentation, including unmarked Huff abscissas.

Run `node verify-all-positive-huff.mjs`. The computation uses integer divisor enumeration, rational elliptic-coordinate reconstruction and explicit square checks. Further finite sums of points can be explored separately. The generalized Huff model and progression-source motivation follow [D. Moody, Arithmetic progressions on Huff curves](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=908329).
