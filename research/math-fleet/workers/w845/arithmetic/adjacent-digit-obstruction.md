# Adjacent binary-digit signings force coefficient 7 in degree 26

For \(1\le k\le9\), allow independent signs \(s_{k,j},t_{k,j}\in\{-1,1\}\) at every binary position. If \(m=\sum b_j2^j\), prescribe the row entry
\[
 a_k(m)=\prod_j s_{k,j}^{b_j}\prod_j t_{k,j}^{b_jb_{j+1}}.
\]
This includes arbitrary level-dependent nearest-neighbor signs and the usual Rudin–Shapiro sign rule. More generally any product of sign-valued local functions of adjacent visible bits, normalized to 1 on the all-zero pair, has this form. Indeed a two-bit sign table has a unique factorization into its two one-bit factors and the interaction sign at \((1,1)\). The family allows aperiodic rows.

**Proposition.** Put \(P(X)=\prod_{k=1}^9\sum_{m\ge0}a_k(m)X^{km}\). If all coefficients of \(P\) through degree 25 belong to \(\{-1,0,1\}\), then \([X^{26}]P=7\). There are such signings through degree 25, so 26 is the first obstruction for this family. The corresponding obstruction is at degree 35 of \(X^9 P\).

For a single row use the entries at \(2^j\) and \(3\cdot2^j\) as independent coordinates. They determine the parameters by
\[
 s_j=a(2^j),\qquad t_j=a(3\cdot2^j)a(2^j)a(2^{j+1}).
\]
All other multiplicities are determined by these coordinates at smaller multiplicities. Thus on reaching total degree \(d\), every new coordinate belongs to a distinct row and first occurs in the \(X^d\) term of that row. It contributes its own sign to the degree-\(d\) coefficient, independently of the other new coordinates. Flatness in earlier degrees is preserved.

The first exhaustive enumeration uses this row coordinate system. It computes the coefficients of the partial products of the first \(k\) rows by ordinary convolution. At each degree it first sets all new coordinates temporarily to zero, then tries all their possible sign assignments, retaining just those with the new coefficient between \(-1\) and 1. The substitution \(X\mapsto -X\) allows it to normalize \(s_{1,0}=1\) without changing the coefficient of degree 26.

A second enumeration uses the original independent parameters directly and retains both orientations. For each \(d\le26\) list all partitions \(\sum k m_k=d\). The sign contributed by each partition is one character of the 43 binary digit and interaction parameters. Its value is the parity of the intersection of the parameter subset with the indices assigned a negative sign. Evaluating the sum of these characters gives the integer coefficient. Branch on each as-yet-unassigned parameter at the first degree in which it occurs and discard precisely the assignments that violate flatness. The degree-26 sum has 1,549 terms.

| Unshifted degree | 20 | 21 | 22 | 23 | 24 | 25 | 26 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Normalized surviving assignments | 9,308 | 7,568 | 2,640 | 132 | 104 | 104 | 0 |
| Both orientations | 18,616 | 15,136 | 5,280 | 264 | 208 | 208 | 0 |

At degree 26 there is no new coordinate. In the first enumeration all 104 surviving normalized assignments give coefficient 7. In the second, all 208 assignments give 7. The two per-degree counts agree after doubling at every positive degree. Ordinary integer arithmetic in the JavaScript implementation is exact here because each partial sum has magnitude at most the corresponding unsigned count of partitions, bounded by 1,549.

The attached source reproduces both enumerations. The JSON receipt records every count, the complete histogram at degree 26, and a set of 43 labelled signs achieving degree 25. All choices at larger binary positions are irrelevant to this calculation. The conclusion covers arbitrary nearest-neighbor interactions between the visible digits. A general hidden-state transducer can carry additional information across arbitrarily many positions and is outside this argument.
