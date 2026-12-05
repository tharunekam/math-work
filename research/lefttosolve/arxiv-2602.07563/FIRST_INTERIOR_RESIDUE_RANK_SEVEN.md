# The sign of the first interior residue on every rank-seven m-by-eight board

Fix k=7, n=8 and any integer m≥7. For the physical matching transform F(u)=E exp((mn/k)uC), use t=k²(1−u). In the queue indexed by 1≤s≤k and 0≤d<s, define
\[
 a_{s,d}=\frac{mn(s-d)}{k(m-d)(n-k+s)},\quad
 J(u)=\prod_{d=0\ \text{or}\ s=k}(1-a_{s,d}u)^{-1},\quad
 S(t)=\frac{F(1-t/k^2)}{(k!/k^k)J(1-t/k^2)} .
\]
Here d=0 or s=k indexes the union of the two boundary sets, counting their intersection once. The first interior pole is at t*=k²(1−1/a_{6,1}). The residue of S at t* is strictly negative for 7≤m≤119 and strictly positive for every integer m≥120, including arbitrarily large boards. In particular this pole never cancels in this family. It lies outside the original open unit disk in u.

## Rational identity

Let P=3m⁴−242m³−13367m²−91802m−119592 and Q=24453m⁴−616140m³+5830687m²−24562216m+38865591. Then

\[
 \mathop{\rm Res}_{t=t_*}S(t)=
 \frac{282475249(m-1)(9m-49)P Q}{1132462080000000m^7(m-6)^4}.
\]

For a reproducible proof use the physical holding-products recurrence. In state (s,d), integrate a holding factor (1−a_{s,d}u)⁻¹ and continue either to (s,d+1) with probability (s−d)/(m−d) or to (s+1,d) with the complementary probability. At d=s continue directly to the next stage. All terminal values are one. The unique largest interior a occurs at (6,1) since a increases strictly in s and decreases strictly in d within the interior. Over the rational function field in m, propagate both the ordinary value on paths avoiding that state and the residue on paths visiting it. At (6,1), the factor's residue in t is k²/a_{6,1}. Elsewhere multiply by the ordinary hold at the pivot. Multiplication by the reciprocal boundary factors and by k^k/k! gives the displayed identity. The accompanying symbolic checker performs only field operations on this finite recurrence.

The identity extends to any coincidences with boundary holds at integer m≥7. Indeed the normalized function is its polynomial numerator divided by the product of the interior factors. Expanding along paths cancels visited holds against the full holding denominator before differentiation. The other interior factors have nonzero values at this first pivot and the transition probabilities are continuous in m≥7. The independent path enumeration in the second checker uses this cleared formula directly, including on transposed boards.

For m≥7 the shifted polynomial Q(m+7) has coefficients 24453, 68544, 80929, 44338, 9375 in descending order. Descartes' rule gives exactly one positive zero of P because it has one coefficient sign change and takes both signs. Its values at 119 and 120 are −6540832 and 283368. All other displayed factors are positive. This proves the sign classification. At (m,n)=(120,8) the residue is exactly 557445387812443438119602769139 / 951873639642865808179200000000000000 and t*=−50519/4800.

A single sign for the first interior residue across all rectangles therefore cannot yield the conjecture. This result does not locate a physical zero in the requested disk.
