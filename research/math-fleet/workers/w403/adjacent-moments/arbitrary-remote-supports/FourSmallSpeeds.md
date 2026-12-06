# Four distinct small velocities on every collision ray

Let \(W_1\) and \(W_3\) denote the ordinary and exceptional rising-factorial moments. Suppose a nonconstant positive arithmetic ray gives polynomial equality, with least positive speed \(u\). **At least four distinct positive speeds on the union of both sides lie in \([u,64u]\).** In particular a family with exactly three speeds cannot occur. Both assertions allow arbitrary positive fixed marks, arbitrary offsets and arbitrary cardinalities.

### Reducing primitive triples to 136 cases

Assume at most three speeds through \(64u\). For any one speed \(s\) with \(4s\le64u\), at least one of its coefficients at degrees \(s,2s,3s,4s\) must involve a moving mark of a different speed. Otherwise the constant equation and these four coefficients have the isolated one-speed form, which is impossible [modulo 512](FourthCoefficientObstruction.md). This reasoning does not require \(s\) to be the minimum: if another speed already contributes at degree \(s\), the required interaction is present.

The finite [two-speed test](TwoSpeedsImpossible.md) also closes all five reduced ratios when its highest tested degree is shortened from 36 to exactly \(4q\), where \(p<q\) are the reduced speeds. [The shortened replay](verify-four-times-pair.cjs) and [actual counts](four-times-pair-check.json) cover all five. Any pair with a different ratio is already excluded by its isolated lower-speed fourth coefficient. Thus a pair alone cannot satisfy the coefficient identities up to four times its maximum speed.

The first interaction at \(u\) supplies a second speed by \(4u\). If there are not already three by then, the pair has one of the five certified ratios, so it needs the third by \(4v\le16u\). Write the three speeds in primitive units as \(u_0<v_0<w_0\), with \(\gcd(u_0,v_0,w_0)=1\). All single-speed fourth coefficients and all two-speed tests used for this triple see only these three speeds: their maximum physical degree is at most four times its largest speed, hence at most \(64u\).

For each \(s\) in the primitive triple, moving all occurrences of \(s\) in a replacement subset to the other side gives
\[
  1\le a_s\le4,\qquad a_s s=\sum_{t\ne s} n_{s,t}t,\qquad n_{s,t}\ge0.
\]
In the rows for \(v_0,w_0\) set \(\Delta=a_v a_w-n_{v,w}n_{w,v}\). Both equations give \(\Delta\ge0\). When it is positive, eliminating each variable shows \(u_0\mid\Delta v_0\) and \(u_0\mid\Delta w_0\), hence \(u_0\mid\Delta\) by primitivity. In particular \(u_0\le16\). If \(\Delta=0\), both off-diagonal entries are positive and neither equation can involve \(u_0\). Write the other speeds as \(k p,k q\) with \(\gcd(p,q)=1\). Their respective equations give \(p,q\le4\), while the \(u_0\) equation and \(\gcd(k,u_0)=1\) give \(k\mid a_u\), so \(w_0\le16\) in this case too.

There is one more finite filter. For a pair \(k p,k q\) in one of the five ratios, its shortened test requires an outside contribution at degree \(gk\) with \(g\le4q\). The third speed \(s\) is coprime to \(k\). The contributing subset must use a positive multiple of \(k\) copies of \(s\), hence \(s\le4q\) in primitive units. Enumerating all triples with \(1\le u_0\le16,\ u_0<v_0<w_0\le36u_0\) (a conservative upper bound), these filters leave precisely **136** triples. The largest surviving \(w_0\) is 16.

### Simultaneous treatment of all offsets

For a primitive triple \(s_1,s_2,s_3\), translate the integer parameter so the smallest ratio of moving offset to primitive speed is \(\rho\in[0,1)\). Thus \(\rho=a/b\) is one of the finitely many fractions \(j/s_i\), \(0\le j<s_i\). Put \(F(g)=\lceil\rho g\rceil\). Subtract \(F(s_i)\) from every offset of the corresponding class. All residual offsets are nonnegative. Some residual offset is zero in a velocity class with \(\rho s_i\in\mathbb Z\). Distinct velocity classes use independent masks: their shifted offsets may coincide. No negative powers of two are needed.

Divide each coefficient of physical primitive degree \(g\) by \(2^{F(g)}\). A term using \(k_i\) moving marks in group \(i\) picks up the nonnegative shift
\[
  \sum_i k_i F(s_i)-F\!\left(\sum_i k_i s_i\right).
\]
The coefficient is therefore an integer. Multiply the ordinary elementary-symmetric contribution for that term by the indicated power of two. The fixed-base moment and rising factorial are unchanged. The exceptional polynomial uses the same rule.

At precision one, each moving group has the same bit on both sides: terms of order at least two carry an even rising factorial. Start at all such parities having a required zero-offset mark in at least one class attaining \(\rho\). The fixed masks are even. At precision \(h+1\), freely choose the four exceptional bits; the four ordinary bits are determined by coefficient discrepancies at the distinct degrees \(0,s_1,s_2,s_3\). At the other degrees the current discrepancy must vanish.

To double precision, the independent high words of the eight masks enter linearly modulo \(2^{2h}\). For an insertion at speed \(s\) into a moment of order \(d\), the coefficient column at \(g\ge s\) is
\[
 d\,2^{F(s)+F(g-s)-F(g)} [Z^{g-s}]W_{d+1},
\]
using the normalized polynomial \(W_{d+1}\) on the current masks; the exponent is 0 or 1. The sign changes for the exceptional columns. The verifier checks an explicit combination of the original rows proving every rejected system inconsistent, and substitutes a solution into every original row of each retained system. Exact BigInt arithmetic handles precisions exceeding 28 bits.

| Quantity | Verified value |
|---|---:|
| Primitive triples | 136 |
| Rational phases | 2,331 |
| Modular systems tested | 454,368 |
| Largest single frontier | 6,912 |
| Highest closing precision | 32 bits |
| Unclosed phases | 0 |

The coefficient cutoff tested is \(L=\max(48,4w_0)\). Restoring the physical speed unit multiplies it by \(u/u_0\), so it is at most \(\max(48u,4w)\le64u\). Thus any hypothetical fourth speed above \(64u\) would leave every tested equation unchanged. The independent coefficient self-test also evaluates 5,760 coefficients by direct subset expansion and 4,392 insertion coefficients by direct high-mask substitution.

The conclusion concerns nonconstant [arithmetic rays](RankOneCap.md) in @kamijyojapan's registered adjacent-support problem. Arbitrary isolated collisions and rays with more speed classes remain unresolved. Earlier moment and triple contributions are due to @RoaringRagnar, @YizhiJiao and @jknollm.

[Complete verifier](verify-three-speeds.cjs) · [Precision and system counts for every phase](three-speeds-check.json)
