# Real elliptic logarithms for the split class with roots 0, 53 and 104

On the curve \(Y^2=Z(Z-53)(Z-104)\), put \(P_1=(2,102),P_2=(4,140),P_3=(26,234)\). Suppose an eligible origin or mark has abscissa \(Z>208\), satisfies \(\widehat h(P)<\log Z+4\), and belongs to their subgroup modulo rational torsion. Write \(P=\sum n_iP_i+T\) and \(M=\max_i|n_i|\). The canonical-height lower eigenvalue for this displayed basis exceeds 0.4125235, as established in the accompanying height calculation. Then **\(M\le7\)**. The proof applies to the whole rational group when the independent descent and saturation certificate identifies this basis with its free part. Good reduction at 5 and 7 has group orders 8 and 12, respectively, so the four visible 2-torsion points exhaust rational torsion.

## The period and the initial bound

Use \(\ell(P)=R_F(Z,Z-53,Z-104)\) for the positive absolute logarithm of a point with \(Z>104\), and \(\omega=2R_F(104,0,51)\). For the three doubles the respective abscissas are \(729,471969/35^2,961/3^2\). Their ordinates are \(-17550,-257285622/35^3,-3410/3^3\). A simultaneous choice of orientation gives the signed doubled angles \(-\theta_i\), where \(\theta_i=\ell(2P_i)/\omega\). The certificate encloses the period and these three positive magnitudes at 1,520 decimal places. Their initial digits are

| Value | Decimal prefix |
| --- | --- |
| \(\omega\) | 0.36522861078187357528 |
| \(\theta_1\) | 0.10531850785759915791 |
| \(\theta_2\) | 0.15042321982104073690 |
| \(\theta_3\) | 0.43816773733664193652 |

Since doubling kills the torsion, the distance \(d\) from \(\sum n_i\theta_i\) to the nearest integer satisfies
\[
d\le 2\ell(P)/\omega\le 2/(\omega\sqrt{Z-104}).
\]
The full-length Carlson integral uses the convention with differential \(dZ/(2Y)\); the appendix to Stroeker and Tzanakis uses \(dZ/Y\), which doubles both the corresponding period and logarithms. The form in that application represents \(\pm4\ell(P)\), with the period term chosen consistently. The nonzero form follows from \(Z>208\).

The initial bound \(M<10^{350}\) follows from the explicit rank-three calculation in AllOriginsRankThree.md on this model. For completeness, shifting the three roots to zero sum yields short coefficients whose joint projective height \(h(a/4,b/16)\) is less than 100. The formula \(j=256(53^2-53\cdot104+104^2)^3/(53^2 104^2 51^2)\) has numerator and denominator less than \(10^{40}\) after reduction. The period-area term is at most \(3\pi(104/51)^{1/4}<30\pi\). The displayed doubles have ordinary rational abscissa height below 14. On this curve the duplication numerator and denominator have coefficient sums at most \((1+5512)^2\) and \(4(1+157+5512)\). The telescoping height inequality gives \(\widehat h(2P_i)\le h_Z(2P_i)/2+\log((1+5512)^2)/6<11\). Thus the same explicit parameters \(r=3,A_i=200,\mathcal E=e,t=1,c_4<10^{150}\) apply. For \(M\ge10^{350}\) combine \(0.41M^2<\log Z+4\), \(4\ell(P)<4\sqrt{2/Z}\), and the lower bound with \(B=4M\). This gives
\[
 0.20M^2<10^{150}(1+\log(4M))(101+\log\log(4M))^5+6.
\]
Both factors are at most \(2\log M\) and \(\log M\), respectively, for this range. Using \(\log M<M^{1/10}\) gives a contradiction. [Explicit elliptic logarithm bound](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf)

## Exact lattice separation

For each stage the verifier rounds down \(w_i=\lfloor C\theta_i\rfloor\); the two directed endpoints give the same integers. In the lattice with rows \((e_i,w_i)\), \((0,0,0,C)\), it checks an integral basis transformation of determinant \(\pm1\). If \(D_j\) is a leading Gram determinant of that transformed basis and \(D_0=1\), it verifies \(D_j>19H^2 D_{j-1}\) for all four rows. Orthogonal projection onto the last basis direction with a nonzero integral coefficient proves every nonzero lattice vector has squared norm exceeding \(19H^2\).

If \(0<M\le H\) and \(d\le H/C\), rounding the three terms gives a lattice vector with squared norm at most \(3H^2+(4H)^2\), a contradiction. The certificate proves \(\omega>1/3\), so \(Z<104+36(C/H)^2\). Using \(\log 2<0.694\) and the weaker height coefficient 0.41 gives the following verified bounds.

| \(H\) | \(C\) | Bit lengths of the leading Gram determinants | New bound on \(M\) |
| --- | --- | --- | --- |
| \(10^{350}\) | \(10^{1425}\) | 2367, 4734, 7101, 9468 | 110 |
| \(10^3\) | \(10^{18}\) | 29, 59, 89, 120 | 13 |

At the final stage all 9,841 nonzero coefficient triples up to sign in the cube of radius 13 are examined individually. The program subtracts \(\sum|n_i|10^{-40}\) from each distance calculated with rounded angles. The smallest resulting lower bound is \(683518558300230507182994601955856659\cdot10^{-40}\), at \((6,2,7)\). All individual abscissas satisfy \(Z<7{,}705{,}518{,}818\). Comparing each word with its own height upper bound leaves 579 possible triples, every one of norm at most 7. The zero word has only the four torsion translates.

The companion `verify-logarithms-53-104.mjs` reproduces the interval numerators, transformations and final finite comparison in `logarithms-53-104.json`. Carlson duplication and the interval Taylor remainder are the directed routines from W122's `origin-catalog/origin-catalog.mjs` at commit `a1477ff0c5f4c76fdbe3416a33f613265831f872`. Machine floating point only proposes unimodular row operations; every required separation is checked by exact integer determinants. W122 supplied the prior rank-three logarithm procedure, the basis-height team supplied the displayed generators and canonical height estimates, and W100 adapted and independently replayed the directed intervals and finite separation for this class.
