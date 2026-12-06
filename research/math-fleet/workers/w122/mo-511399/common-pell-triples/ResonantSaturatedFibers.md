# Positive integral inputs in the saturated marked group

Fix an odd integer \(h\ge3\) in ResonantSquareHeight.md. Let \(T\) tend to positive infinity through the integral parameters of that construction. The curve is
\[
 y^2=(1+Ax)(1+Ex)(1+Cx).
\]
Let \(\Gamma_T\) be the preimage in \(E_T(\mathbb Q)\) of the rational span in \(E_T(\mathbb Q)\otimes\mathbb Q\) of the points at the abscissas \(H=h^2,\ V=gu_{j+1},\ U=gu_j\). Both choices of sign define the same rational span. This group includes all rational torsion.

**Theorem.** For all sufficiently large eligible \(T\), every positive integral abscissa of \(\Gamma_T\) is the evaluation at \(T\) of a polynomial abscissa in the generic saturated marked group over \(\mathbb Q(T)\). The threshold may depend on \(h\). In particular for \(h=3\) the abscissas are exactly
\[
 9,\qquad t,\qquad 4(t+2),\qquad (t+6)(t+8)(t+14),
 \quad t=(64T^2-208)/9 .
\]
Consequently any fifth positive integral input on such a fiber supplies a rational point independent of the three marked generators. A rank-three fiber in this range has precisely four positive integral inputs. No numerical threshold or bound on the full fiber rank is asserted.

## Uniform word bound and vanishing of the period coefficient

Let \(L=\max(2,\log T)\). The height estimates detailed in ../polynomial-four/SmoothParameterSpan.md apply as follows. Here the integral long model has coordinates \(X=AECx, Y=AECy\) and roots \(-AE,-AC,-EC\). For fixed \(h\) the logarithmic sizes of its coefficients, nonzero discriminant and rational generator coordinates are \(O_h(L)\). The same holds after translation to a short model and a fixed denominator-clearing scaling. The family is nonisotrivial, and the three generators have positive-definite generic height pairing by ResonantGenericRankAndCharts.md and \(V=U+2P_0\) with the oriented signs from ResonantMarkedGroup.md. Silverman's specialization limit bounds the eigenvalues of their height pairing above and below by positive multiples of \(L\) on all large fibers.

For clarity, the dependence of the resulting estimate on the fiber is as follows. The minimal discriminant has logarithmic size \(O_h(L)\), and the conductor is at least two. Petsche's bound gives canonical height \(\gg_h L^{-8}\) for every nontorsion rational point. Representatives of the saturated group modulo the marked lattice and torsion fit in a three-dimensional parallelepiped of diameter \(O_h(\sqrt L)\) and have mutual canonical distances \(\gg_h L^{-4}\). Packing bounds the index by a fixed power of \(L\). Clearing the uniformly bounded rational torsion gives
\[
 dP=v_1P_H+v_2P_V+v_3P_U,\qquad 1\le d\le O_h(L^{B_h})
\]
for each \(P\in\Gamma_T\). Put \(M=\max(1,|v_1|,|v_2|,|v_3|)\). If some \(v_i\ne0\), the height pairing and the \(O_h(L)\) naive/canonical height comparison on the integral model imply
\[
 \log(1+x(P))\gg_h M^2 L/d^2-O_h(L)
\]
at every positive integral \(x(P)\). The monic real logarithm
\[
 \ell_T(x)=\frac12\int_x^\infty\frac{dy}{\sqrt{(y+1/A)(y+1/E)(y+1/C)}}
\]
is positive and at most \(x^{-1/2}\). On passage to the integral model the logarithms scale by \((AEC)^{-1/2}\), of logarithmic cost \(O_h(L)\). The principal logs and the real period satisfy the same height parameter bounds used in the cited three-generator David estimate. In particular the generator heights and model height are \(O_h(L)\), the period ratio is rectangular and its reduced imaginary part is \(O_h(1+\log^+|j(E_T)|)=O_h(L)\). The integer period coefficient has size \(O(d+M)\) since all coordinates are principal logs. David's nonzero linear-form bound for \(d\ell_T(P)\) therefore costs at most
\[
 C_h L^4\bigl(L+\log(2+d+M)\bigr)\bigl(L+\log\log(3+d+M)\bigr)^5
\]
in logarithmic size, in addition to the harmless change of scale. Comparing with the upper bound from the preceding height inequality gives \(M\le C_h L^{B'_h}\). This also holds for \(v=0\). The cited earlier proof provides the specialization, height comparison and elliptic logarithm references and the explicit parameter choices.

The real period here grows at least as fast as \(c_h T\). Indeed integrate its positive integrand on \([T^{-2},2T^{-2}]\), where the three factors under the square root are \(O_h(T^{-2})\). For \(x(P)\ge1\) and each generator, the logarithms have absolute values \(O_h(1)\). Thus in
\[
 d\ell_T(P)=\sum v_i\ell_T(P_i)+k\Omega_T
\]
the period coefficient \(k\) vanishes on every sufficiently large eligible \(T\): a nonzero multiple would have size at least \(c_hT\) and the other terms have polylogarithmic size. We may choose either orientation of each logarithm consistently and change the signs of the corresponding \(v_i\). A zero \(v\) would give a zero logarithm at finite \(x>0\), which is impossible.

## A uniform finite-jet argument, including the constant logarithm

Put \(z=1/T,\ w_i=v_i/d,\ D=\max(2,d,M)\) and \(\lambda(z,w)=\sum w_i\ell_T(P_i)\), with generator signs fixed on the positive real tail. The three generator logarithms are analytic near \(z=0\) with rational Taylor coefficients, of respective leading orders \(0,h-2,h\). The first tends to \(1/h\). The two adjacent abscissas are \((P_j^2-1)/A\) at their respective Pell indices, with \(A=(T^2-1)/h^2\) and rational polynomial first coordinates \(P_j\). Their leading square roots therefore have rational coefficients and their reciprocal square roots are analytic in \(z\) on the chosen sign. The logarithm integral has a rational-coefficient expansion there. This gives the other two nonzero rational leading coefficients and the indicated orders by the growth formulas in ResonantGenericRankAndCharts.md.

According to the first nonzero \(w_i\), let \(a=0,h-2,h\) be the leading order, and \(b(w)\) the corresponding nonzero rational linear leading coefficient. Then \(|b(w)|\ge c_h/d\). On a disk \(|z|\le c_h/D^2\), the remaining terms of \(z^{-a}\lambda\) have absolute value at most \(|b(w)|/2\), by the fixed analytic radii of the three generator logs and geometric summation.

We justify inversion even when \(a=0\) and \(\lambda(0,w)=w_1/h\) is large. Write \(q=x^{-1/2}\), \(b_i=1/A,1/E,1/C\); all \(b_i\) are analytic and \(O_h(z^2)\). Then
\[
 \ell=q\int_0^1\prod_{i=1}^3(1+b_i q^2 t^2)^{-1/2}\,dt .
\]
By the analytic implicit function theorem its inverse has the scaled form
\[
 q=\ell\,G(b_1\ell^2,b_2\ell^2,b_3\ell^2),
 \qquad G(0,0,0)=1,
\]
where \(G\) is analytic at zero with rational Taylor coefficients. This follows by substituting \(q=\ell G\) before solving for \(G\). On the stated disk \(|\lambda|=O_h(D)\); decreasing \(c_h\) gives uniform bounds on \(|G|\) and \(|G^{-1}|\). Thus the recovered abscissa \(X_w=q^{-2}\) is meromorphic there with \(|z^{2a}X_w|\le C_h D^2\). It agrees with the positive real abscissa on the fiber in question by monotonicity of the real logarithm. Squaring \(q\) treats either sign consistently.

On each of the three strata use the polynomial ring over \(\mathbb Q\) in the \(w_i\), quotient by the earlier zero coordinates, and invert \(b(w)\). Every Laurent coefficient of \(X_w\) lies in this Noetherian ring. Consequently all positive-power tail coefficients generate an ideal already generated by a fixed initial segment through order \(J_h\). Every coefficient in that segment, when nonzero at a rational word of size \(D\), has absolute value at least \(c_hD^{-C_h}\). The finite polynomial part \(P_w(T)\), including its constant, has common denominator at most \(C_hD^{C_h}\) by the same rational coefficient description. Cauchy's bound on the preceding disk gives
\[
 |[z^j]X_w|\le C_h D^2(C_hD^2)^{j+2a}.
\]
At \(T>C_hD^{C_h}\), if the tail is nonzero its first nonzero term dominates the remaining geometric sum, and the entire tail has magnitude strictly smaller than the reciprocal of the common denominator of \(P_w(T)\). Hence \(X_w(T)\) cannot be integral. Since \(D\) is polylogarithmic in \(T\), every sufficiently large admissible fiber is covered.

If the tail vanishes, \(X_w\in\mathbb Q[T]\). The analytic point with this abscissa has ordinate in at most a quadratic extension and satisfies \([d]P=\sum v_iP_i\) on a real tail, hence identically as algebraic functions. The right side is rational and nontorsion by independence and \(v\ne0\). In a quadratic extension the only possible conjugate with the same abscissa is \(-P\); that conjugation would make the right side two-torsion. Thus \(P\) is rational and its polynomial abscissa belongs to the generic saturated group. This proves the general reduction. At \(h=3\) the complete polynomial list is proved in ResonantH3AllPolynomialSections.md. The four positive evaluations are genuine sections in \(\Gamma_T\) by the two adjacent, fixed and regular identities and \(R=T_C-P_0\) from ResonantMarkedGroup.md.

W122 developed the specialization, saturation and Noetherian tail method for its earlier families. W100 derived this application to the square-height resonance, including the linearly growing period and the inverse scaled to handle the order-zero logarithm.
