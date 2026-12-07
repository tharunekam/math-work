# The quartic normal form of a signed ternary vector host

Consider a 27-point vector host \(H\) of the regular ternary construction. Number its three signed long totals \(t_0,t_1,t_2\) so that \(D(t_i)=t_{i+1}\) (indices modulo three). The direct local classification supplies this cycle and the linear independence of the three totals. For \(x=\sum_i x_i t_i\), the complete signed map on \(H\), extended by zero at the origin, is
\[
       D_H(x)=\sum_{i=0}^2 t_i x_{i-1}^2(1-x_{i+1}^2).
\]
Indeed, the orbit labelled \(t_i\) consists of \(\pm t_{i-1},\ \pm(t_{i-1}+t_i),\ \pm(t_{i-1}-t_i)\). These are exactly the six vectors with \(x_{i-1}\ne0\), \(x_{i+1}=0\). The field-valued factor in the formula is their indicator. The other eight nonzero vectors give the four short projective directions. This proves the identity at every point.

For any nonzero scalar linear functional \(\lambda\) on \(H\), its degree-four homogeneous part in these coordinates is
\[
       -\sum_i \lambda(t_i)x_{i-1}^2 x_{i+1}^2.
\]
The three monomials are distinct and at least one coefficient is nonzero. Reduced polynomial representation on the ternary cube is unique, so the canonical zero extension has exact degree four. This computation provides the coefficients as well as the degree. The earlier parallel-fibre proof also excludes a cubic predictor on the nonzero points alone.

## A signed indicator formula in arbitrary dimension

Write \(O\) for a long orbit, \(t_O\) for its signed sum, \(U_O=\langle d,t_O\rangle\) for its two-dimensional support, and \(L_O=\langle t_O\rangle\). The six differences in the orbit are exactly \(U_O\setminus L_O\). Therefore any translation-invariant ternary signed Steiner table has
\[
 D(x)=\sum_O t_O\left(\mathbf 1_{U_O}(x)-\mathbf 1_{L_O}(x)\right).
\]
This relation also holds for a partial table when all unspecified values are assigned zero. Each summand vanishes at \(x=0\). It needs the signed six-point orbit rule and disjoint long inputs.

In seven dimensions a subspace \(W\) of codimension \(c\), given by independent linear equations \(a_j(x)=0\), has indicator \(\prod_{j=1}^c (1-a_j(x)^2)\). The two indicators in the preceding formula have degrees at most ten and twelve. It follows that the normalized full signed map has reduced degree at most twelve, regardless of the orientation choices. In the regular model one can also obtain this bound by extending each of the 109 local quartics by a codimension-four host indicator. The localized terms agree at shared short points because they all vanish there.

## Exactly which degree-twelve coefficients survive

Work in fixed ambient coordinates \(x_1,\ldots,x_7\). For any output component \(D_r\), define
\[
       M_{ijr}=\sum_{x\in\mathbb F_3^7}x_i x_jD_r(x).
\]
One long orbit contributes \(t_{O,i}t_{O,j}t_{O,r}\). To see this, sum \(x_ix_j\) at the six points \(\pm d,\ \pm(d+t_O),\ \pm(d-t_O)\). The \(d_i d_j\) and mixed terms cancel, leaving \(t_{O,i}t_{O,j}\). Hence
\[
       M_{ijr}=\sum_O t_{O,i}t_{O,j}t_{O,r}.
\]
For \(i\ne j\), this moment is minus the coefficient of the reduced degree-twelve monomial having exponents one at \(i,j\) and two at the other five coordinates. For \(i=j\), it is minus the coefficient with exponent zero at \(i\) and two elsewhere. This follows from the ternary power sums; the degree-fourteen coefficient vanishes. These monomials exhaust degree twelve.

Thus \(D\) has degree at most ten exactly when all entries of the symmetric three-index array \(\sum_O t_O^{\otimes3}\) vanish. For one scalar component, contract the output index with \(\lambda\). In the seven-dimensional regular model these give at most 84 distinct ternary coefficient tests, indexed by unordered triples with repetitions. Their validity does not require a degree ansatz. Their vanishing would be an additional property of a particular signed construction.

From this directory run `node verify-hole-quartic.mjs ../../../../nonvector-plane-1/bare-after-39/enumerate-vector-host-signs.mjs`. The separate explicit checker reads the direct 3,744-model classifier (Git blob `565c259d74d0d299cfd02554791a2b7601abf473`) at commit `ab8f88eaf1cd5aaa1750096eb008e6db0b2f80e6`. It checks the quartic formula on all 101,088 host points and the signed moment identity in all 67,392 local coordinate tests.
