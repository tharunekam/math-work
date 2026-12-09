# Star-switch optimization under parity-row padding

Written theorem and exact finite replay; not a Lean certificate or the unrestricted root.

Let \(k\ge2,r\ge2,n=k+r\). Start with any square-free graph on \(Q_n\) whose last \(r\) rows are the alternating parity replacements, with arbitrary phases. Its old-row graph \(H_z\) on the \(k\)-cube at each fixed new-bit vector \(z\) is square-free and may depend arbitrarily on \(z\). Write \(I_X,L_X\) for the integer and half-integral optimal gains of the one-parity star switches on parity \(X\) in the unnormalized price \(ae-bN_0\), \(a,b\ge0\), as in star_switch_roof.md. Let \(X_z=X\oplus |z|\pmod 2\).

**General restriction bound.** Both integer and fractional optimum on \(Q_n\) are at most the sum of the corresponding optima on \(H_z\) at parity \(X_z\), with the same unnormalized price. There is an exact nonnegative debt decomposition. In particular replacing a large block of rows does not itself force a favorable one-parity star switch.

For a fixed old vertex \(u\) on the selected parity class of the full cube, denote by \(h\) the number of present new-direction edges at \((u,z)\). On that parity class each new row bit is either \(z_i\) or its complement. Its \(r\) bits thus parametrize one parity class of \(Q_r\). Two new directions determine an arc exactly when the corresponding bits are both zero or both one; the arc goes from 00 to 11, and there are no vacancies. The outgoing minus incoming arc degree on this fiber is
\[
\binom{r-h}{2}-\binom h2=(r-1)(r-2h)/2.
\]
For any feasible fractional label \(f\in[0,1]\), let \(A=\sum_{\text{new-new arcs }x\to y}(f_y-f_x)\ge0\). The new-row edge gain is therefore exactly \(-2A/(r-1)\). All mixed squares are initially nonempty and cannot be full. Their only homogeneous constraints are arcs (possibly none); write \(B=\sum_{\text{mixed arcs }x\to y}(f_y-f_x)\ge0\). Restricting \(f\) to the old slice gives a feasible old fractional label \(f_z\). The full linear gain is exactly
\[
\sum_z W_{H_z,X_z}(f_z)-\left(2a/(r-1)+b\right)A-bB .
\]
The formula holds for integer labels as well. The general bound follows by maximizing each term separately.

**Exact product theorem.** If all \(H_z=H\), then no mixed square contributes an arc: the old-direction edge indicator agrees at the two selected parity corners while the new-direction indicators differ. Thus at least one corner is mixed. For either parity class \(X\) the exact optima are
\[
 I_X(G)=2^{r-1}(I_0(H)+I_1(H)),\qquad
 L_X(G)=2^{r-1}(L_0(H)+L_1(H)).
\]
Indeed take independently optimal labels on each of the two old parity classes, and copy the label of \(u\) to every full-cube vertex above \(u\) on \(X\). This respects all old constraints and all new-new arcs, has \(A=B=0\), and reaches the restriction upper bound. This proves equality for every phase choice. The fractional-to-integer gap is exactly the same sum with the same factor; therefore a gap in the source is not removed by arbitrary parity padding. A graph stationary under all one-parity star switches at a price remains stationary after padding at the corresponding rescaled normalized price.

Write \(E_m=m2^{m-1},F_m=\binom m2 2^{m-2}\). The padded graph has \(e(G)-E_n/2=2^r(e(H)-E_k/2)\) and \(N_0(G)=2^r N_0(H)\). The normalized price \(p-\lambda v\) on \(H\) corresponds to \(\lambda'=(n-1)\lambda/(k-1)\) on \(G\), so that the unnormalized price ratio \(b/a=\lambda E_k/F_k=\lambda' E_n/F_n\) is unchanged. This includes the respective ratio prices when the source has positive surplus and vacancy. The normalized optimum gain for either full parity side is \(k/(2n)\) times the sum of the two normalized source gains. Padding with \(k/n\to0\) does not by itself turn a bounded normalized star-switch gain into a linear vacancy-price bound.

**Rigidity of equality.** If \(a>0,r\ge3\), every product optimizer (integer or fractional) is constant on the fiber above each \(u\). Equality in the restriction bound forces \(A=0\), so labels are equal across every 00--11 arc. The underlying undirected graph of these arcs is connected on each parity class: repeatedly remove two ones to reach zero or a singleton; any two distinct singletons connect through a triple using a third coordinate. Thus all optimal labels are exactly the copied choices of old parity optimizers. For \(r=2\) the odd fiber has two isolated vertices and the constancy assertion is not made.

**Quantitative fiber variance.** For \(r\ge3\), a general feasible fractional label, with mean \(\bar f_u\) on a fiber, and \(A_u\) its arc difference sum, satisfies
\[
 2(r-1)\sum_z(f(u,z)-\bar f_u)^2\le3A_u .
\]
The full distance-two Cayley graph on the fixed parity class has Laplacian eigenvalues \(2j(r-j)\) on restricted Walsh characters of support size \(j\); the only constant character classes have \(j=0,r\). The spectral gap is \(2(r-1)\). Its Dirichlet energy is bounded by the sum of absolute edge differences since labels lie in [0,1]. Route a noncomparable 01--10 edge through each of the \(r-2\) third coordinates with equal weights. If the third bit is zero, first add the two zero bits then remove the two required ones; if it is one, first remove two ones then add two zeros. Each comparable edge is used by exactly two such paths per third coordinate: at its high endpoint if that third bit is one, and at its low endpoint otherwise. Hence the total absolute difference on noncomparable edges is at most twice the comparable sum \(A_u\). This proves the inequality. Consequently for \(r\ge3\) the new-row edge loss is at least \((4/3)\sum_{u,z}(f(u,z)-\bar f_u)^2\). This is an unnormalized estimate and does not imply a dimension-uniform density loss.

The replay checks doubled-flow optimizations, literal star switches, small integer exhaustive optima, varying old layers, phase choices, the debt decomposition, and independent monotone parity-fiber labels. Larger integer optima use the proved layer upper bound and a literal attaining switch, not exhaustive enumeration in the child. The result provides a limitation of the one-parity star-switch approach after uniform padding, not an unrestricted bound. It does not assert that arbitrary near-extremizers are products, nor that their fractional cores are harmless.
