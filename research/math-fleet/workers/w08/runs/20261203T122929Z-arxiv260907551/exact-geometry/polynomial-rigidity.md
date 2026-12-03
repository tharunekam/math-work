# Polynomial rigidity in every dimension

**Theorem.** On a nonempty Euclidean open set, suppose the cubic-symmetric field \(K\) is the restriction of a polynomial in Cartesian position coordinates. If the two dual geodesic midpoints satisfy the local complementary identity, then \(K\) is constant. Its polynomial may have a nonzero constant term and arbitrary lower-degree terms.

The argument uses the fourth and sixth short-chord coefficients, a blow-up at spatial infinity of the polynomial identities, and a tilted endpoint variation along a real tensor eigenvector. It does not require the original midpoint hypothesis outside its given domain.

## A frozen linearized restriction

Write \(C\) for a fixed cubic-symmetric product and \(B_x\) for a product linear in \(x\), individually cubic-symmetric. Suppose the derivatives at \(\epsilon=0\) of the fourth and sixth centered-chord defect coefficients for \(C+\epsilon B_x\) vanish in every direction. We claim that if \(C(e,e)=\lambda e\), \(\lambda\ne0\), then
\[
              \langle B_w(e,e),e\rangle=0\quad\hbox{for every }w. \tag{1}
\]
Replace \(e\) by \(e/\lambda\) to normalize \(\lambda=1\), without assuming that the rescaled vector has unit norm. Put \(L=C(e,\cdot)\), \(b=B_e(e,e)\), and \(p(w)=\langle B_w(e,e),e\rangle\).

First \(b=0\). The fourth coefficient gives \((2L+I)b=0\). The sixth coefficient evaluated in this eigendirection then gives \(b=0\): the linear-in-\(B\) part of the sixth-order obstruction is \(b\) in the normalization \(C(e,e)=e\), as proved by the independent scalar geodesic computation in [the sixth-order note](../higher-order/sixth-order-obstruction.md). Explicitly the linearized dual midpoint sum on endpoints \(\pm ae\) is
\[
 \tfrac12[(\log\cosh a)^2+\log\cosh a-a^2+(a/2)\tanh a]\,b
 =a^6 b/360+O(a^8).
\]

Pair the vector fourth coefficient with its chord direction \(h\). With \(q=C(h,h)\) this gives the scalar polynomial
\[
 5\langle B_q(h,h),h\rangle-2\langle q,B_h(h,h)\rangle=0 .
\]
Differentiating it in \(h\) at \(e\), in the direction \(w\), gives \(10p(Lw)-2p(w)=0\), since \(b=0\). Self-adjointness of \(L\) shows that the Riesz vector of \(p\) belongs to its \(1/5\) eigenspace. It remains to test \(w\) in this eigenspace.

Consider the positive connection \(C+\epsilon B_x\) and endpoints \(\pm a(e+\tau w)\), for scalar \(\tau\). Reflection about zero converts the negative midpoint to the negative of the positive midpoint for \(C-\epsilon B_x\). This uses that \(B_x\) is odd in the position, and the connections are reversible. The linearized defect is therefore twice the \(\epsilon\)-variation of the positive midpoint. By hypothesis its fourth and sixth chord coefficients are zero, also after differentiation in \(\tau\). In particular it suffices to compute the sixth coefficient of the mixed variation.

At \(\epsilon=\tau=0\), write the base geodesic as \(s(t)e\), so its equation is \(s''+(s')^2=0\), with \(s(0)=-a\), \(s(1)=a\). Its midpoint coordinate is \(m_a=\log\cosh a\). The endpoint tilt at \(\epsilon=0\) is a Jacobi field \(j(s)w\), since \(Lw=w/5\). The scalar function solves
\[
 j_{ss}-\tfrac35 j_s=0,\quad j(\pm a)=\pm a,\qquad
 j(s)=a\frac{e^{ks}-\cosh(ka)}{\sinh(ka)},\quad k=\tfrac35 .
\]
At \(\tau=0\) the field variation with respect to \(\epsilon\) is zero on the whole curve, because its forcing is \(-s(s')^2B_e(e,e)=0\) and its endpoints are fixed. Consequently, upon taking the additional \(\tau\)-derivative, the variation of the left-hand Jacobi operator multiplies a zero field. On the right-hand side differentiate \(-B_\gamma(\gamma',\gamma')\). Its first term is \(-(s')^2j(s)B_w(e,e)\). Its other term has zero inner product with \(e\), because it is proportional to \(B_e(e,w)\) and \(b=0\). Taking the inner product of the remaining mixed field with \(e\), and changing variables from \(t\) to \(s\), we get
\[
 V_{ss}+V_s=-p(w)j(s),\quad V(-a)=V(a)=0.
\]
This sign on \(V_s\) uses \(Le=e\) and \(s''=-(s')^2\).

The particular solution, divided formally by the linear factor \(p(w)\), is
\[
 P(s)=-\frac{a e^{ks}}{k(k+1)\sinh(ka)}+a\coth(ka)s.
\]
The homogeneous solutions are \(1,e^{-s}\), so subtract the affine interpolant of \(P(\pm a)\) in the coordinate \(e^{-s}\). At \(s=m_a\) its left and right endpoint weights are \(e^{-a}/(2\cosh a)\) and \(e^a/(2\cosh a)\). Thus
\[
\begin{split}
 V(m_a)=p(w)\Big[&
 \frac{a}{k(k+1)\sinh(ka)}
 \Big(\frac{\cosh((k+1)a)}{\cosh a}-(\cosh a)^k\Big)\\
 &+a\coth(ka)(\log\cosh a-a\tanh a)\Big]
 =-\frac{7}{22500}p(w)a^6+O(a^8).
\end{split}
\]
The fourth coefficient cancels at \(k=3/5\). The sixth does not. Thus \(p(w)=0\) on the \(1/5\) eigenspace, proving (1).

## Extracting a frozen affine variation at infinity

Suppose the polynomial degree is \(m>0\), write \(P_m\) for its nonzero highest homogeneous component, and choose \(y\) so \(C=P_m(y)\ne0\). All components of the fourth and sixth centered-chord coefficients are polynomial expressions in finite jets of \(K\) and in the test direction. This follows from the zero-boundary geodesic Taylor recursion in [the sixth-order note](../higher-order/sixth-order-obstruction.md). They vanish on the open set of the hypothesis, hence they vanish as polynomials everywhere. Cubic symmetry likewise extends polynomially.

For \(R>0\) set \(s_R=R^{-m}\), \(G_R(z)=s_RK(Ry+s_Rz)\) and \(C_R=G_R(0)\). The same fourth and sixth coefficient identities hold for \(G_R\), by affine covariance of geodesics and their Euclidean centers under translations and dilations. This assertion concerns finite coefficients and follows directly from their vanishing for \(K\) at \(Ry\). Constant tensors \(C_R\) satisfy the exact midpoint identity by reflection. As \(R\to\infty\), put \(\sigma_R=R^{-m-1}\). Then
\[
 C_R\to C,\qquad
 \frac{G_R(z)-C_R}{\sigma_R}\longrightarrow B_z=(DP_m)_y[z]
\]
in every fixed finite jet norm on bounded subsets. For instance the first derivative is \(R^{-2m}DK(Ry)=\sigma_R((DP_m)_y+O(R^{-1}))\), and the \(j\)-th derivative for \(j\ge2\) is \(O(\sigma_R^j)\). Subtract the two zero coefficients at \(G_R\) and \(C_R\), divide by \(\sigma_R\), and let \(R\to\infty\). Polynomial dependence on the jets gives precisely the frozen linearized hypotheses for \(C,B\) above.

The nonzero real cubic of \(C\) has a sphere extremum with nonzero value. There is therefore a vector \(e\) with \(C(e,e)=\lambda e\), \(\lambda\ne0\). By (1), \(\langle B_y(e,e),e\rangle=0\). But Euler homogeneity gives \(B_y=mP_m(y)=mC\), so this scalar is \(m\lambda |e|^2\ne0\). This contradiction proves the theorem.

More generally the same argument excludes an affine tangent limit at a nonzero constant with a derivative direction \(B_y=mC\), \(m\ne0\), if the normalized fourth and sixth coefficients vanish. The polynomial hypothesis supplied this tangent limit at infinity. A smooth field on a bounded open set need not supply an analogous limit.
