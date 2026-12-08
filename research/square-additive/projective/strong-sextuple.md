# A local obstruction to square-rescaling a Diophantine sextuple

Dujella, Kazalicki and Petričević give a rational Diophantine sextuple whose first two elements form a strong pair. Each pair of distinct entries has square product-plus-one. The first two entries also satisfy this on their own diagonals. Put these two entries on both sides, partition the remaining four into two pairs, and adjoin zero on both sides. This gives six ordered five-by-five matrices with all 25 entries of the form 1 + ab square in the rationals.

**None of the six matrices can be turned into an additive square grid by multiplying rows and columns by nonzero rational squares.** The obstruction already appears modulo 53 on every rational choice of multipliers. It applies to this particular sextuple and these assignments. The general square-additive existence question remains open.

## The necessary pole

Normalize a separated rescaling by dividing by its entry at (0,0). The resulting entries are u(a)v(b)(1+ab), where u(0)=v(0)=1 and u,v are nonzero rational squares. If these entries are additive, subtract the zero row and the zero column. The equality
`u(a)v(b)(1+ab)=u(a)+v(b)-1`
implies
`ab=−(1−1/u(a))(1−1/v(b))`.
All marks other than the appended zeros are nonzero. Fixing one nonzero mark on each side gives a single nonzero rational t with
`1/u(a)=1−a/t` and `1/v(b)=1+tb`.
Conversely, if these factors are nonzero rational squares, their reciprocals give an additive rescaling by the same identity. This argument also covers separate multipliers with a common square class giving square entries, since each normalized multiplier is the ratio of two nonzero square entries along the zero boundary.

Write t=m/n in lowest terms. For a mark c=C/D written in lowest terms, the factors on the two sides are (Dm−Cn)/(Dm) and (Dn+Cm)/(Dn). Thus if the former is a rational square, `mD(Dm−Cn)` is an integer square. For two marks c,e on the same side, the product `D_c(D_c m−C_c n) D_e(D_e m−C_e n)` is also an integer square, since the omitted denominator is itself a square. The corresponding conditions hold on the right with `n` and a plus sign. This uses the elementary fact that an integer which is a rational square has an integer square root, by lowest terms. Pair products are necessary even when m or n vanishes in the residue field.

## The modulus and checks

The six published rationals have invertible denominators modulo 53. Their residues in source order are 39, 50, 16, 52, 37 and 0. Each scaled linear numerator above reduces to the indicated linear form times a nonzero square. Therefore the square conditions apply to m times each left form (m−cn), n times each right form (n+cm), and pairwise products of forms on each side. Relatively prime m,n never both vanish modulo 53. The tests are homogeneous of degree two, so each pair may be normalized to (h,1) or (1,0). The Lean finite certificate verifies that every one of the 6 × 54 normalized cases violates a necessary condition; it also verifies that the test accepts every modular square. Both theorems compile with no axioms.

The Python replay checks the six rational inputs, the strong entries, all fifteen off-diagonal products and every partition over the listed prime powers. Modulo 49 and modulo 113 each independently exclude all six partitions as well.

[Original sextuple, Theorem 2 and the worked example](https://web.math.pmf.unizg.hr/~duje/pdf/strongDKP.pdf).
