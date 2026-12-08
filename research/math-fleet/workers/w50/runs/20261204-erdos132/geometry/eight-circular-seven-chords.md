# Eight circular sites with at most seven internal distances

Let A contain at least seventeen distinct planar sites and at most eight positive pair distances. If eight sites B lie on one circle and determine at most seven positive distances among themselves, all of A lies on that circle or at its center.

This is an ordinary finite-elimination proof. It uses the earlier nine-site implication, the regular host result for orders 8 through 18, and the arbitrary eight-term circle progression result. A counterexample would consequently have exactly eight sites on the original circle. The other sites include at least eight points off the circle and away from its center. The finite calculation below produces an upper bound of fourteen total sites for the hardest remaining family when there are exactly eight on the circle.

## Rotation differences of the eight pins

Identify the circle with the complex unit circle, put U=B/B and let H be its stabilizer. Write h=|H| and k for the number of H-cosets meeting B. Each chord specifies a quotient and its inverse, so |U|≤15. Kneser's theorem gives (2k−1)h≤15 and kh≥8. A single occupied coset places B in a regular polygon with at most fifteen vertices.

Suppose h=1. Then |U|=15. Translate B to contain 1 and work in the group it generates. Kemperman's critical-pair theorem (Theorem 3 of Even-Zohar and Lev, *Small asymmetric sumsets*, https://math.haifa.ac.il/seva/Papers/SmallF2n.pdf) applied to B and its inverse forces an elementary pair: otherwise B is a union of full cosets of a nontrivial proper finite subgroup F with one more coset partially occupied. B generates the group, so there is at least one full coset. All quotients, including those from the partial coset to itself, then form a union of whole F-cosets, contradicting trivial stabilizer. The elementary cases give an eight-term circular progression or a regular host with fifteen or sixteen vertices. The previously verified results cover both cases.

For h,k≥2, the integer bounds leave (2,4), (3,3), (4,2), or (5,2). If (h,k)=(2,4), B consists of four whole antipodal pairs. Its four cosets have exactly seven quotients in the quotient circle, with trivial stabilizer there. The same critical-pair argument for four points gives four consecutive cosets, or a regular host of quotient order seven or eight. The latter lifts to a regular polygon of order fourteen or sixteen. For (3,3) there are three triangle cosets with one missing pin. The three cosets have exactly five quotients and form a progression: two of the three unordered differences must agree up to inversion, since the quotient circle has at most one involution. For (4,2) there are two whole squares. For (5,2) there are two pentagons missing two pins. If both missing pins lie in one pentagon, their separation is one or two steps; if split, the starting vertex of either coset can be chosen separately. For the triangle model the missing pin is in an outer or middle coset.

Write the resulting pins as u^l σ^j for 0≤l<k, 0≤j<h, with σ primitive of order h, deleting the indicated entries. If the order of uH is ≤2(k−1), the regular host has order at most 2h(k−1)≤12 and is already covered. For larger quotient order, the only trace identifications in these host chords and along the axes below are the formal ones: t+t⁻¹=v+v⁻¹ implies t=v or t=v⁻¹. Every remaining coincidence of different exponents would force the excluded bound for the order of uH. In particular there are six old lengths for the two squares and seven for the other models.

## Points off all perpendicular bisectors

At such a point all eight spokes are distinct. With q old pin distances, at most 8−q spokes may be fresh, so at least three of the first 3+(8−q) spokes are distinct old labels. Three noncollinear unit-circle pins uniquely determine the two split coordinates X,Y by their distance differences. The program enumerates the assignments, substitutes the Cramer expressions into the original squared-distance equations, and takes exact polynomial gcds for the other required old spokes. It removes roots on the unit circle, on a bisector, or of the excluded finite orders. No roots remain in any of the seven models.

## Points on perpendicular bisectors

Set u=z² and fix a primitive 2h-th root ξ with ξ²=σ. Every supporting line is t z^a ξ^j, for t real, its exponent a the sum of two layer indices and j the sum of pin phases modulo h. On that axis two pins have the same projection exactly when their normalized traces agree. For old squared length o and trace p the equation is 1+t²−tp=o. Multiply all traces and old lengths by a common monomial s; two different matched old projections determine t=N/D by subtraction. At most 8−q distinct projections are fresh. Trying two old matches among the first 2+(8−q) projections is exhaustive. Each further required old match contributes the equation s(D²+N²)−NDp−D²o=0 in the scaled p,o conventions.

The calculation works over Q(ξ)[z] with integer polynomial pseudo-division and exact coefficient-field conjugation. Gcds discard zero denominators, t=0, t=±1 and the explicitly covered low orders. The program splits surviving squarefree polynomial factors by gcd until each surviving parameter has a fixed collection of candidate rational-coordinate sites. For each axis, equality of positions is tested by cross multiplication. When the number of candidates plus the eight pins and center is already below seventeen this yields an immediate upper bound.

For the two-square family some parameter factors allow eight, twelve or sixteen individual off-circle candidates. The last stage computes every required squared distance from the rational split coordinates. Distinct distance labels are compared by polynomial gcd and a proper nonconstant divisor triggers a further split. It then enumerates subsets of the center and candidate points whose union with the eight pins uses at most eight distinct positive distances. Working over algebraic roots without a real-unit-circle filter can only enlarge the admissible census. The largest upper bound over the 96 factors is fourteen. With four antipodal pairs in progression the bound is eleven and with the missing middle triangle pin it is ten; all other nonregular models outside the preceding progression case have bound nine.

| Coset size | Layers | Omitted linear indices | Old lengths | Off-axis seeds | Axial seeds | Surviving factors | Upper bound with exactly eight circular pins |
|---|---|---|---:|---:|---:|---:|---:|
| 2 | 4 | none | 7 | 840 | 1512 | 6 | 11 |
| 3 | 3 | 0 | 7 | 840 | 1638 | 0 | 9 |
| 3 | 3 | 3 | 7 | 840 | 1890 | 12 | 10 |
| 5 | 2 | 0, 1 | 7 | 840 | 1638 | 0 | 9 |
| 5 | 2 | 0, 2 | 7 | 840 | 1638 | 0 | 9 |
| 5 | 2 | 0, 5 | 7 | 840 | 1890 | 0 | 9 |
| 4 | 2 | none | 6 | 1200 | 2160 | 96 | 14 |

The hypotheses only bound distances internal to the specified eight pins by seven. Configurations in which eight circular pins already determine eight distances require another argument. The canonical finite assertion for unrestricted sets remains open.
